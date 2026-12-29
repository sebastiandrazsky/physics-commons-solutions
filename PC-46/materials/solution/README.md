# One-file solution of PC-46 and the run of the registered checker

`Solution.lean` (in the folder `submission` beside `materials`) proves the registered theorem `exists_regularKerrSource` in a single file. The registered checker `check.py`, unchanged and with its default limits, accepted it:

```
{"valid": true, "level": "A", "milestone": "L4", "score": 1, "message": "accepted 1/1: ['exists_regularKerrSource']; time all:756s"}
```

The run took 756 s on our machine. The outer script of the task package stops the checker after 600 s. On our machine the file would therefore not pass through that script. We have not measured the time on the official machine.

The full output is in `check_output.txt`. The first three lines there come from our wrapper, the last line from the checker.

## How the file was made

The readable version of the proof is the Lean project `KerrSource`. `Solution.lean` is made from the same source modules by a script. The script needs our working folder and is not included; the file can be checked without it.

- The definitions of the challenge stand at the top, word for word, as the submission format requires.
- 153 modules follow in the order of their dependence. Modules that the theorem does not need were left out.
- Comments, blank lines and unnecessary indentation were removed, because the checker accepts at most 2,000,000 bytes. The file has 1,972,487 bytes and 29,585 lines.
- Long names were replaced by short ones for the same reason. `names.tsv` lists 3289 of them, old and new. A third column names the module if the replacement holds only there. Names of generated notation are not listed.
- At one place `sq` became `_root_.sq`. In a single file the project's own function `sq` hides the Mathlib lemma of that name.

`Solution.lean` is hard to read. To study the proof, use the project.

## Command

`run_official.sh` in this folder is our own wrapper. It calls `runner.py` and expects a prepared container; both are here to show what was run. It copies the verifier folder of the task package and `Solution.lean` into the container, tests the sandbox, and starts the checker in the verifier folder:

```
run_official.sh <folder with Solution.lean>
python3 -I check.py /workspace/submission      (what the wrapper starts)
```

The task package is not included here, since its terms do not allow redistribution.

## Machine and versions

| | |
|---|---|
| Computer | Apple M2, Linux virtual machine with 8 cores and 14 GB of memory, aarch64 |
| Image | ubuntu:24.04, the digest that the task package names |
| Lean | 4.35.0, commit eb6cafb7 |
| Mathlib | commit 56a00585 |
| Physlib | commit 4a0b4acf |
| Sandbox | bubblewrap 0.9.0, called through the package's own script |
| `check.py` | SHA-256 begins 056ced3d95af2764 |
| `Solution.lean` | SHA-256 begins 82184aeca7c7e070 |

## Differences from the official environment

- The processor is aarch64. The official image is built for amd64.
- The virtual machine has 14 GB of memory. The task asks for 32 GB.
- The official judge uses its own isolation program, which we do not have. The package's sandbox script then uses bubblewrap. The judge's setting for the number of Lean threads is not applied.
- The container runs in privileged mode, because bubblewrap needs it here.
- The Lean toolchain was taken from an existing installation of the same commit, not unpacked from the release archive. `elan` is not installed.
- Physlib is present but not compiled. The solution imports only Mathlib.

## Time and memory

No other Lean job ran at the same time. The checker needed 756 s, of which compiling took roughly 530 s. The rest was the export and the check by the kernel. All processes together used at most 12.1 GB of private memory.

The time limits are 1800 s in `check.py`, 900 s for the verifier in the task description, and 600 s in the outer script. Our time is below the first two and above the third. The file `problem.yaml` of the package also has a timeout entry of 300 s; we do not know which program uses it, and our time is above it too.

The time depends on the state of the machine. On 29 December 2026 the checker accepted the same file again, but the run took 1248 s, because other programs held much of the memory. That is above the 900 s of the task description.

We tried to shorten the time with a different order of the declarations. The checker accepted two such versions, in 804 s for the first and 785 s and 839 s for the second. They were not faster than 756 s, so the first file was kept.

## Controls

An earlier version of the file, without the `_root_.sq` correction, was rejected after 455 s with a type error at that line.

Three altered copies of the accepted file were run with the same command. In each, one thing was changed.

| Change | Verdict | Reason given | Time |
|---|---|---|---|
| Statement of the lemma `norm_laws` (line 789): a factor 2 added | rejected | unsolved goals, lines 797 and 819 | 492 s |
| Definition: 8π replaced by 4π in Einstein's equation (line 137) | rejected | unsolved goals, line 28954 | 481 s |
| Proof of the lemma `b_bs` (line 15344) replaced by `sorry` | rejected | illegal axiom `sorryAx` | 654 s |

The first two copies fail because the proof no longer compiles. They do not test the comparison of the statement with the registered one. That comparison was tested separately with a small example, in which a changed statement was rejected.
