"""Own helper, runs inside the container "official": python3 -I runner.py <run dir>.
<run dir>/verifier = verifier folder, <run dir>/sub/Solution.lean, <run dir>/opb-bwrap. Installs opb-bwrap, proves that the
sandbox is the real one (else stops), runs check.py unchanged the way tests/run_check.py does, reports time and memory."""
import fcntl, hashlib, json, os, re, shutil, signal, subprocess, sys, tempfile, threading, time
R = sys.argv[1]; L = "/opt/lean-env"; B = L + "/bin"
signal.signal(signal.SIGTERM, lambda *_: sys.exit(3))   # so that the temporary folders are removed
oom = lambda: int(dict(l.split() for l in open("/sys/fs/cgroup/memory.events"))["oom_kill"])   # kills in this container
free = lambda: int(next(l for l in open("/proc/meminfo") if l.startswith("MemAvailable")).split()[1]) / 2**20
lock = open("/run/official.lock", "w")
work = tempfile.mkdtemp(prefix="pc-check-")
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()[:16]
rc = 3; p = None
try:
    try: fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError: print("waiting for the lock", flush=True); fcntl.flock(lock, fcntl.LOCK_EX)
    shutil.copy(R + "/opb-bwrap", B + "/opb-bwrap"); os.chmod(B + "/opb-bwrap", 0o755)
    for n in ("bwrap", "bwrap.real"):
        if not os.path.islink(f"{B}/{n}"): os.symlink("opb-bwrap", f"{B}/{n}")
    # sandbox proof: own PID namespace, no network interface but lo, read-only root, nothing on stderr
    q = subprocess.run([B + "/bwrap", "--ro-bind", "/", "/", "--tmpfs", "/tmp", "--dev", "/dev", "--proc", "/proc", "--unshare-all",
        "--die-with-parent", "--", "/bin/sh", "-c", "ls /sys/class/net /proc | grep -c '^[0-9]' ; cat /proc/net/dev | grep -c : ; "
        "touch /opt/x 2>/dev/null && echo WRITABLE; readlink /proc/self/ns/pid"], capture_output=True, text=True)
    o = q.stdout.split()
    ok = q.returncode == 0 and not q.stderr and len(o) == 3 and int(o[0]) <= 5 and o[1] == "1" and o[2] != os.readlink("/proc/self/ns/pid")
    print("sandbox:", "real bubblewrap, works" if ok else f"NOT WORKING {q.returncode} {o} {q.stderr[:300]}", flush=True)
    if not ok: sys.exit(3)
    pkg = work + "/pkg"; shutil.copytree(R + "/verifier", pkg)
    shutil.rmtree("/workspace/submission", ignore_errors=True); shutil.copytree(R + "/sub", "/workspace/submission")
    print("sha256 check.py", sha(pkg + "/check.py"), "Challenge", sha(pkg + "/lean/Challenge.lean"), "Solution", sha("/workspace/submission/Solution.lean"), flush=True)
    env = {"PATH": f"{L}/elan/toolchains/leanprover--lean4---v4.35.0/bin:{B}:/usr/bin:/bin", "HOME": work, "TMPDIR": work, "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8"}
    if os.environ.get("LEAN_CHECK_TIMEOUT"): env["LEAN_CHECK_TIMEOUT"] = os.environ["LEAN_CHECK_TIMEOUT"]
    peak = [0, 0]; stop = threading.Event()
    def anon():
        while not stop.wait(0.5):
            t = 0
            for d in os.listdir("/proc"):
                if d.isdigit():
                    try: s = dict(l.split()[:2] for l in open(f"/proc/{d}/status") if l.startswith(("RssAnon", "VmRSS")))
                    except OSError: continue
                    t += int(s.get("RssAnon:", 0)); peak[1] = max(peak[1], int(s.get("VmRSS:", 0)))
            peak[0] = max(peak[0], t)
    th = threading.Thread(target=anon, daemon=True); th.start(); t0 = time.time(); k0 = oom()
    print(f"memory available at the start: {free():.1f} GB", flush=True)
    p = subprocess.Popen([sys.executable, "-I", "check.py", "/workspace/submission"], cwd=pkg, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", start_new_session=True)
    out = p.communicate()[0]
    shutil.rmtree("/workspace/submission", ignore_errors=True)
    dt = time.time() - t0; stop.set(); th.join()
    print(out, end="")
    v = None
    for l in out.splitlines()[::-1]:
        if l.startswith("{"):
            try: v = json.loads(l); break
            except ValueError: pass
    print(f"exit {p.returncode}; {dt:.0f} s (the judge entry allows 600 s in all); peak private memory of all processes {peak[0]/2**20:.2f} GB; "
          f"largest process (with mapped files) {peak[1]/2**20:.2f} GB")
    acc = p.returncode == 0 and isinstance(v, dict) and v.get("valid") is True
    # a rejection counts only if nothing was killed: this machine is shared and has less memory than the official one
    killed = oom() > k0 or re.search(r"exited with (code )?(134|137|139)|out of memory", out)
    timeout = isinstance(v, dict) and re.search(r"first rejection \[\w+\]: timeout", v.get("message", ""))
    rc = 0 if acc else 2 if killed or timeout or p.returncode or not isinstance(v, dict) else 1
    print("VERDICT:", ["ACCEPTED", "REJECTED", "NO VERDICT" + (" (a process was killed, probably out of memory: run again)" if killed else " (time limit of check.py: LEAN_CHECK_TIMEOUT=seconds raises it)" if timeout else "")][rc])
finally:
    if p and p.poll() is None: os.killpg(p.pid, signal.SIGKILL); p.wait()
    shutil.rmtree(work, ignore_errors=True); shutil.rmtree(R, ignore_errors=True)
sys.exit(rc)
