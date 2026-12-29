import Ring.Id.Dec
/-! Generated file: the decomposition identity in real variables. -/
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace Ring5
/-- `T = x ρ^n` -/
def Rp (ρ x T : ℝ) (n : ℕ) : Prop := T = x * ρ ^ n
namespace Rp
variable {ρ x y T U : ℝ} {n m : ℕ}
theorem con (z : ℤ) : Rp ρ z z 0 := by simp [Rp]
theorem var (x : ℝ) : Rp ρ x x 0 := by simp [Rp]
theorem add (h : Rp ρ x T n) (h' : Rp ρ y U n) : Rp ρ (x + y) (T + U) n := by unfold Rp at *; rw [h, h']; ring
theorem sub (h : Rp ρ x T n) (h' : Rp ρ y U n) : Rp ρ (x - y) (T - U) n := by unfold Rp at *; rw [h, h']; ring
theorem mul (h : Rp ρ x T n) (h' : Rp ρ y U m) : Rp ρ (x * y) (T * U) (n + m) := by unfold Rp at *; rw [h, h']; ring
theorem up (h : Rp ρ x T n) : Rp ρ x (ρ * T) (n + 1) := by unfold Rp at *; rw [h]; ring
end Rp
/-- `16 X/(m-1)` -/
def p16 (s t M Q c b z e4 L : ℝ) : ℝ := ((((((((((((z * z) * (z * z)) * (s - 1)) * (16 + (((L * L) * (b * b)) * (c * c)))) - ((((z * z) * (z * z)) * (t - 1)) * ((16 * (b * b)) + ((L * L) * (c * c))))) + ((((t * t) * s) * ((z * z) - s)) * ((L * L) + ((16 * (b * b)) * (c * c))))) - ((((s * s) * t) * ((z * z) - t)) * ((16 * (c * c)) + ((L * L) * (b * b))))) + ((((((M * (z * z)) * b) * c) * (s - t)) * ((z * z) - (s * t))) * ((4 + L) * (4 + L)))) + (((((((2 * e4) * Q) * (4 + L)) * c) * (1 - (b * b))) * ((z * z) - (s * t))) * ((2 * ((z * z) + (s * t))) - ((z * z) * (s + t))))) + ((((((((2 * b) * (1 - (c * c))) * M) * (z * z)) * (s - t)) * Q) * (4 + L)) * ((2 * ((2 * ((z * z) + (s * t))) - ((z * z) * (s + t)))) - ((M * (z * z)) * (((z * z) + (s * t)) - (2 * (s + t))))))) + (((1 - (b * b)) * (1 - (c * c))) * ((((((4 * e4) * (Q * Q)) * ((2 * ((2 * ((z * z) + (s * t))) - ((z * z) * (s + t)))) - ((M * (z * z)) * (((z * z) + (s * t)) - (2 * (s + t)))))) * ((2 * ((z * z) + (s * t))) - ((z * z) * (s + t)))) - ((4 * (Q * Q)) * (((2 * ((2 * ((z * z) + (s * t))) - ((z * z) * (s + t)))) - ((M * (z * z)) * (((z * z) + (s * t)) - (2 * (s + t))))) * ((2 * ((2 * ((z * z) + (s * t))) - ((z * z) * (s + t)))) - ((M * (z * z)) * (((z * z) + (s * t)) - (2 * (s + t)))))))) - (((2 * L) * (z * z)) * ((((z * z) + (s * t)) * (s + t)) - (4 * (s * t))))))) + ((((((2 * L) * (z * z)) * (s - t)) * ((z * z) - (s * t))) * (1 + (b * b))) * (1 + (c * c))))
def qq0 (t ρ M Q c b z sk e4 L s1 : ℝ) : ℝ := ((((ρ * ((s1 - t) * ((1 + (ρ * ρ)) - t))) * (((((sk * (4 + L)) * (1 + (c * c))) + ((z * (4 - L)) * (1 - (c * c)))) * (((z * (sk * (4 + L))) * (1 + (b * b))) - (((sk * sk) * (4 - L)) * (1 - (b * b))))) - ((((sk * (4 + L)) * (2 * c)) + ((z * ((-1) * (M * ((4 * Q) * (sk * sk))))) * (1 - (c * c)))) * (((-1) * (((M * z) * (sk * (4 + L))) * (2 * b))) - ((e4 * ((4 * Q) * (sk * sk))) * (1 - (b * b))))))) - (((2 * (((1 + (ρ * ρ)) - t) * ((1 + (ρ * ρ)) - t))) * (1 - (c * c))) * (((4 - L) * (((z * (sk * (4 + L))) * (1 + (b * b))) - (((sk * sk) * (4 - L)) * (1 - (b * b))))) - (((-1) * ((4 * Q) * (sk * sk))) * (((-1) * (((M * z) * (sk * (4 + L))) * (2 * b))) - ((e4 * ((4 * Q) * (sk * sk))) * (1 - (b * b)))))))) + (((1 - (b * b)) * (1 - (c * c))) * (((4 * ((((1 + (ρ * ρ)) - t) * ((1 + (ρ * ρ)) - t)) + ((ρ * (s1 - t)) * (ρ * (s1 - t))))) * (((4 - L) * (4 - L)) - (((-1) * ((4 * Q) * (sk * sk))) * ((-1) * ((4 * Q) * (sk * sk)))))) - (((4 * (ρ * ((s1 - t) * ((1 + (ρ * ρ)) - t)))) * z) * (((4 - L) * (4 - L)) - (((-1) * ((4 * Q) * (sk * sk))) * ((-1) * (M * ((4 * Q) * (sk * sk))))))))))
def qq1 (t ρ M Q c b z sk e4 L s1 : ℝ) : ℝ := (((((((1 + (ρ * ρ)) - t) * ((1 + (ρ * ρ)) - t)) + ((ρ * (s1 - t)) * (ρ * (s1 - t)))) * (((((1 - (b * b)) * (1 - (c * c))) * ((z * z) * z)) * (((4 - L) * (4 - L)) - (((M * M) * M) * (((4 * Q) * (sk * sk)) * ((4 * Q) * (sk * sk)))))) + ((((sk * (4 + L)) * (1 + (c * c))) * ((z * (sk * (4 + L))) * (1 + (b * b)))) - (((sk * (4 + L)) * (2 * c)) * ((-1) * (((M * z) * (sk * (4 + L))) * (2 * b))))))) + ((((ρ * (s1 - t)) * (ρ * (s1 - t))) - (((1 + (ρ * ρ)) - t) * ((1 + (ρ * ρ)) - t))) * ((((1 - (c * c)) * z) * (((4 - L) * ((z * (sk * (4 + L))) * (1 + (b * b)))) - (((-1) * (M * ((4 * Q) * (sk * sk)))) * ((-1) * (((M * z) * (sk * (4 + L))) * (2 * b)))))) + ((1 - (b * b)) * ((((sk * (4 + L)) * (1 + (c * c))) * ((sk * sk) * (4 - L))) - (((sk * (4 + L)) * (2 * c)) * (e4 * ((4 * Q) * (sk * sk))))))))) - ((((8 * (ρ * ((s1 - t) * ((1 + (ρ * ρ)) - t)))) * (1 - (b * b))) * (1 - (c * c))) * (((((z * z) - 2) * ((4 - L) * (4 - L))) - (2 * (((4 * Q) * (sk * sk)) * ((4 * Q) * (sk * sk))))) + (e4 * (((4 * Q) * (sk * sk)) * ((4 * Q) * (sk * sk)))))))
def qq2 (t ρ M Q c b z sk e4 L s1 : ℝ) : ℝ := ((((ρ * ((s1 - t) * ((1 + (ρ * ρ)) - t))) * (((((sk * (4 + L)) * (1 + (c * c))) - ((z * (4 - L)) * (1 - (c * c)))) * (((z * (sk * (4 + L))) * (1 + (b * b))) + (((sk * sk) * (4 - L)) * (1 - (b * b))))) - ((((sk * (4 + L)) * (2 * c)) - ((z * ((-1) * (M * ((4 * Q) * (sk * sk))))) * (1 - (c * c)))) * (((-1) * (((M * z) * (sk * (4 + L))) * (2 * b))) + ((e4 * ((4 * Q) * (sk * sk))) * (1 - (b * b))))))) + (((2 * ((ρ * (s1 - t)) * (ρ * (s1 - t)))) * (1 - (c * c))) * (((4 - L) * (((z * (sk * (4 + L))) * (1 + (b * b))) + (((sk * sk) * (4 - L)) * (1 - (b * b))))) - (((-1) * ((4 * Q) * (sk * sk))) * (((-1) * (((M * z) * (sk * (4 + L))) * (2 * b))) + ((e4 * ((4 * Q) * (sk * sk))) * (1 - (b * b)))))))) + (((1 - (b * b)) * (1 - (c * c))) * (((4 * ((((1 + (ρ * ρ)) - t) * ((1 + (ρ * ρ)) - t)) + ((ρ * (s1 - t)) * (ρ * (s1 - t))))) * (((4 - L) * (4 - L)) - (((-1) * ((4 * Q) * (sk * sk))) * ((-1) * ((4 * Q) * (sk * sk)))))) - (((4 * (ρ * ((s1 - t) * ((1 + (ρ * ρ)) - t)))) * z) * (((4 - L) * (4 - L)) - (((-1) * ((4 * Q) * (sk * sk))) * ((-1) * (M * ((4 * Q) * (sk * sk))))))))))
theorem dec (s t ρ M Q c b z sk e4 L s1 : ℝ) (h0 : ρ ≠ 0) (hz : z * ρ = 1 + ρ ^ 2) (hsk : sk * ρ = 1 - ρ ^ 2) (hs1 : s1 * ρ ^ 2 = 1 + ρ ^ 2)
    (he4 : e4 * ρ ^ 2 = 4 * ρ ^ 2 - M ^ 2 * (1 + ρ ^ 2) ^ 2) (hL : L * ρ ^ 4 = Q ^ 2 * (1 - ρ ^ 2) ^ 2 * (4 * ρ ^ 2 - M ^ 2 * (1 + ρ ^ 2) ^ 2)) :
    4 * ((sk * sk) * (sk * sk)) * (ρ * ρ) * p16 s t M Q c b z e4 L = (ρ * ρ) * ((s1 - s) * (s1 - s)) * qq0 t ρ M Q c b z sk e4 L s1
      + ρ * ((s1 - s) * (s - (1 + ρ * ρ))) * qq1 t ρ M Q c b z sk e4 L s1 + ((s - (1 + ρ * ρ)) * (s - (1 + ρ * ρ))) * qq2 t ρ M Q c b z sk e4 L s1 := by
  replace hz : Rp ρ z ((1 : ℤ) + ρ * ρ) 1 := by unfold Rp; push_cast; linear_combination -hz
  replace hsk : Rp ρ sk ((1 : ℤ) - ρ * ρ) 1 := by unfold Rp; push_cast; linear_combination -hsk
  replace hs1 : Rp ρ s1 ((1 : ℤ) + ρ * ρ) 2 := by unfold Rp; push_cast; linear_combination -hs1
  replace he4 : Rp ρ e4 (((4 : ℤ) : ℝ) * (ρ * ρ) - M * M * (((1 : ℤ) + ρ * ρ) * ((1 : ℤ) + ρ * ρ))) 2 := by unfold Rp; push_cast; linear_combination -he4
  replace hL : Rp ρ L (Q * Q * (((1 : ℤ) - ρ * ρ) * ((1 : ℤ) - ρ * ρ)) * (((4 : ℤ) : ℝ) * (ρ * ρ) - M * M * (((1 : ℤ) + ρ * ρ) * ((1 : ℤ) + ρ * ρ)))) 4 := by unfold Rp; push_cast; linear_combination -hL
  have r0 := Rp.mul (Rp.var (ρ := ρ) ρ) (Rp.var (ρ := ρ) ρ)
  have r1 := Rp.add (Rp.con (ρ := ρ) (1)) r0
  have r2 := Rp.mul hz hz
  have r3 := Rp.mul (Rp.var (ρ := ρ) s) (Rp.var (ρ := ρ) t)
  have r4 := Rp.add (Rp.var (ρ := ρ) s) (Rp.var (ρ := ρ) t)
  have r5 := Rp.up r3
  have r6 := Rp.up r5
  have r7 := Rp.sub r2 r6
  have r8 := Rp.up r3
  have r9 := Rp.up r8
  have r10 := Rp.add r2 r9
  have r11 := Rp.mul (Rp.con (ρ := ρ) (2)) r10
  have r12 := Rp.mul r2 r4
  have r13 := Rp.sub r11 r12
  have r14 := Rp.mul (Rp.con (ρ := ρ) (2)) r13
  have r15 := Rp.mul (Rp.var (ρ := ρ) M) r2
  have r16 := Rp.mul (Rp.con (ρ := ρ) (2)) r4
  have r17 := Rp.up r16
  have r18 := Rp.up r17
  have r19 := Rp.sub r10 r18
  have r20 := Rp.mul r15 r19
  have r21 := Rp.up r14
  have r22 := Rp.up r21
  have r23 := Rp.sub r22 r20
  have r24 := Rp.mul hL hL
  have r25 := Rp.mul (Rp.var (ρ := ρ) b) (Rp.var (ρ := ρ) b)
  have r26 := Rp.mul (Rp.var (ρ := ρ) c) (Rp.var (ρ := ρ) c)
  have r27 := Rp.up (Rp.con (ρ := ρ) (4))
  have r28 := Rp.up r27
  have r29 := Rp.up r28
  have r30 := Rp.up r29
  have r31 := Rp.add r30 hL
  have r32 := Rp.mul r2 r2
  have r33 := Rp.sub (Rp.var (ρ := ρ) s) (Rp.con (ρ := ρ) (1))
  have r34 := Rp.mul r32 r33
  have r35 := Rp.mul r24 r25
  have r36 := Rp.mul r35 r26
  have r37 := Rp.up (Rp.con (ρ := ρ) (16))
  have r38 := Rp.up r37
  have r39 := Rp.up r38
  have r40 := Rp.up r39
  have r41 := Rp.up r40
  have r42 := Rp.up r41
  have r43 := Rp.up r42
  have r44 := Rp.up r43
  have r45 := Rp.add r44 r36
  have r46 := Rp.mul r34 r45
  have r47 := Rp.sub (Rp.var (ρ := ρ) t) (Rp.con (ρ := ρ) (1))
  have r48 := Rp.mul r32 r47
  have r49 := Rp.mul (Rp.con (ρ := ρ) (16)) r25
  have r50 := Rp.mul r24 r26
  have r51 := Rp.up r49
  have r52 := Rp.up r51
  have r53 := Rp.up r52
  have r54 := Rp.up r53
  have r55 := Rp.up r54
  have r56 := Rp.up r55
  have r57 := Rp.up r56
  have r58 := Rp.up r57
  have r59 := Rp.add r58 r50
  have r60 := Rp.mul r48 r59
  have r61 := Rp.sub r46 r60
  have r62 := Rp.mul (Rp.var (ρ := ρ) t) (Rp.var (ρ := ρ) t)
  have r63 := Rp.mul r62 (Rp.var (ρ := ρ) s)
  have r64 := Rp.up (Rp.var (ρ := ρ) s)
  have r65 := Rp.up r64
  have r66 := Rp.sub r2 r65
  have r67 := Rp.mul r63 r66
  have r68 := Rp.mul (Rp.con (ρ := ρ) (16)) r25
  have r69 := Rp.mul r68 r26
  have r70 := Rp.up r69
  have r71 := Rp.up r70
  have r72 := Rp.up r71
  have r73 := Rp.up r72
  have r74 := Rp.up r73
  have r75 := Rp.up r74
  have r76 := Rp.up r75
  have r77 := Rp.up r76
  have r78 := Rp.add r24 r77
  have r79 := Rp.mul r67 r78
  have r80 := Rp.up r79
  have r81 := Rp.up r80
  have r82 := Rp.add r61 r81
  have r83 := Rp.mul (Rp.var (ρ := ρ) s) (Rp.var (ρ := ρ) s)
  have r84 := Rp.mul r83 (Rp.var (ρ := ρ) t)
  have r85 := Rp.up (Rp.var (ρ := ρ) t)
  have r86 := Rp.up r85
  have r87 := Rp.sub r2 r86
  have r88 := Rp.mul r84 r87
  have r89 := Rp.mul (Rp.con (ρ := ρ) (16)) r26
  have r90 := Rp.mul r24 r25
  have r91 := Rp.up r89
  have r92 := Rp.up r91
  have r93 := Rp.up r92
  have r94 := Rp.up r93
  have r95 := Rp.up r94
  have r96 := Rp.up r95
  have r97 := Rp.up r96
  have r98 := Rp.up r97
  have r99 := Rp.add r98 r90
  have r100 := Rp.mul r88 r99
  have r101 := Rp.up r100
  have r102 := Rp.up r101
  have r103 := Rp.sub r82 r102
  have r104 := Rp.mul (Rp.var (ρ := ρ) M) r2
  have r105 := Rp.mul r104 (Rp.var (ρ := ρ) b)
  have r106 := Rp.mul r105 (Rp.var (ρ := ρ) c)
  have r107 := Rp.sub (Rp.var (ρ := ρ) s) (Rp.var (ρ := ρ) t)
  have r108 := Rp.mul r106 r107
  have r109 := Rp.mul r108 r7
  have r110 := Rp.mul r31 r31
  have r111 := Rp.mul r109 r110
  have r112 := Rp.add r103 r111
  have r113 := Rp.mul (Rp.con (ρ := ρ) (2)) he4
  have r114 := Rp.mul r113 (Rp.var (ρ := ρ) Q)
  have r115 := Rp.mul r114 r31
  have r116 := Rp.mul r115 (Rp.var (ρ := ρ) c)
  have r117 := Rp.sub (Rp.con (ρ := ρ) (1)) r25
  have r118 := Rp.mul r116 r117
  have r119 := Rp.mul r118 r7
  have r120 := Rp.mul r119 r13
  have r121 := Rp.up r120
  have r122 := Rp.up r121
  have r123 := Rp.add r112 r122
  have r124 := Rp.mul (Rp.con (ρ := ρ) (2)) (Rp.var (ρ := ρ) b)
  have r125 := Rp.sub (Rp.con (ρ := ρ) (1)) r26
  have r126 := Rp.mul r124 r125
  have r127 := Rp.mul r126 (Rp.var (ρ := ρ) M)
  have r128 := Rp.mul r127 r2
  have r129 := Rp.sub (Rp.var (ρ := ρ) s) (Rp.var (ρ := ρ) t)
  have r130 := Rp.mul r128 r129
  have r131 := Rp.mul r130 (Rp.var (ρ := ρ) Q)
  have r132 := Rp.mul r131 r31
  have r133 := Rp.mul r132 r23
  have r134 := Rp.up r133
  have r135 := Rp.up r134
  have r136 := Rp.add r123 r135
  have r137 := Rp.sub (Rp.con (ρ := ρ) (1)) r25
  have r138 := Rp.sub (Rp.con (ρ := ρ) (1)) r26
  have r139 := Rp.mul r137 r138
  have r140 := Rp.mul (Rp.con (ρ := ρ) (4)) he4
  have r141 := Rp.mul (Rp.var (ρ := ρ) Q) (Rp.var (ρ := ρ) Q)
  have r142 := Rp.mul r140 r141
  have r143 := Rp.mul r142 r23
  have r144 := Rp.mul r143 r13
  have r145 := Rp.mul (Rp.var (ρ := ρ) Q) (Rp.var (ρ := ρ) Q)
  have r146 := Rp.mul (Rp.con (ρ := ρ) (4)) r145
  have r147 := Rp.mul r23 r23
  have r148 := Rp.mul r146 r147
  have r149 := Rp.sub r144 r148
  have r150 := Rp.mul (Rp.con (ρ := ρ) (2)) hL
  have r151 := Rp.mul r150 r2
  have r152 := Rp.mul r10 r4
  have r153 := Rp.mul (Rp.con (ρ := ρ) (4)) r3
  have r154 := Rp.up r153
  have r155 := Rp.up r154
  have r156 := Rp.sub r152 r155
  have r157 := Rp.mul r151 r156
  have r158 := Rp.sub r149 r157
  have r159 := Rp.mul r139 r158
  have r160 := Rp.up r159
  have r161 := Rp.up r160
  have r162 := Rp.up r161
  have r163 := Rp.up r162
  have r164 := Rp.add r136 r163
  have r165 := Rp.mul (Rp.con (ρ := ρ) (2)) hL
  have r166 := Rp.mul r165 r2
  have r167 := Rp.sub (Rp.var (ρ := ρ) s) (Rp.var (ρ := ρ) t)
  have r168 := Rp.mul r166 r167
  have r169 := Rp.mul r168 r7
  have r170 := Rp.add (Rp.con (ρ := ρ) (1)) r25
  have r171 := Rp.mul r169 r170
  have r172 := Rp.add (Rp.con (ρ := ρ) (1)) r26
  have r173 := Rp.mul r171 r172
  have r174 := Rp.up r173
  have r175 := Rp.up r174
  have r176 := Rp.up r175
  have r177 := Rp.up r176
  have r178 := Rp.add r164 r177
  have r179 := Rp.up (Rp.con (ρ := ρ) (4))
  have r180 := Rp.up r179
  have r181 := Rp.up r180
  have r182 := Rp.up r181
  have r183 := Rp.sub r182 hL
  have r184 := Rp.mul hsk hsk
  have r185 := Rp.mul (Rp.con (ρ := ρ) (4)) (Rp.var (ρ := ρ) Q)
  have r186 := Rp.mul r185 r184
  have r187 := Rp.up (Rp.con (ρ := ρ) (4))
  have r188 := Rp.up r187
  have r189 := Rp.up r188
  have r190 := Rp.up r189
  have r191 := Rp.add r190 hL
  have r192 := Rp.mul hsk r191
  have r193 := Rp.mul (Rp.var (ρ := ρ) b) (Rp.var (ρ := ρ) b)
  have r194 := Rp.sub (Rp.con (ρ := ρ) (1)) r193
  have r195 := Rp.mul (Rp.var (ρ := ρ) c) (Rp.var (ρ := ρ) c)
  have r196 := Rp.sub (Rp.con (ρ := ρ) (1)) r195
  have r197 := Rp.mul hz hz
  have r198 := Rp.mul (Rp.con (ρ := ρ) (-1)) r186
  have r199 := Rp.mul (Rp.var (ρ := ρ) M) r186
  have r200 := Rp.mul (Rp.con (ρ := ρ) (-1)) r199
  have r201 := Rp.mul r184 r183
  have r202 := Rp.mul he4 r186
  have r203 := Rp.mul (Rp.var (ρ := ρ) c) (Rp.var (ρ := ρ) c)
  have r204 := Rp.add (Rp.con (ρ := ρ) (1)) r203
  have r205 := Rp.mul r192 r204
  have r206 := Rp.mul (Rp.con (ρ := ρ) (2)) (Rp.var (ρ := ρ) c)
  have r207 := Rp.mul r192 r206
  have r208 := Rp.mul hz r192
  have r209 := Rp.mul (Rp.var (ρ := ρ) b) (Rp.var (ρ := ρ) b)
  have r210 := Rp.add (Rp.con (ρ := ρ) (1)) r209
  have r211 := Rp.mul r208 r210
  have r212 := Rp.mul (Rp.var (ρ := ρ) M) hz
  have r213 := Rp.mul r212 r192
  have r214 := Rp.mul (Rp.con (ρ := ρ) (2)) (Rp.var (ρ := ρ) b)
  have r215 := Rp.mul r213 r214
  have r216 := Rp.mul (Rp.con (ρ := ρ) (-1)) r215
  have r217 := Rp.sub r1 (Rp.var (ρ := ρ) t)
  have r218 := Rp.up (Rp.var (ρ := ρ) t)
  have r219 := Rp.up r218
  have r220 := Rp.sub hs1 r219
  have r221 := Rp.mul r220 r217
  have r222 := Rp.mul (Rp.var (ρ := ρ) ρ) r221
  have r223 := Rp.mul hz r183
  have r224 := Rp.mul r223 r196
  have r225 := Rp.add r205 r224
  have r226 := Rp.mul hz r200
  have r227 := Rp.mul r226 r196
  have r228 := Rp.up r227
  have r229 := Rp.up r228
  have r230 := Rp.add r207 r229
  have r231 := Rp.mul hz r183
  have r232 := Rp.mul r231 r196
  have r233 := Rp.sub r205 r232
  have r234 := Rp.mul hz r200
  have r235 := Rp.mul r234 r196
  have r236 := Rp.up r235
  have r237 := Rp.up r236
  have r238 := Rp.sub r207 r237
  have r239 := Rp.mul r201 r194
  have r240 := Rp.sub r211 r239
  have r241 := Rp.mul r202 r194
  have r242 := Rp.up r241
  have r243 := Rp.up r242
  have r244 := Rp.sub r216 r243
  have r245 := Rp.mul r201 r194
  have r246 := Rp.add r211 r245
  have r247 := Rp.mul r202 r194
  have r248 := Rp.up r247
  have r249 := Rp.up r248
  have r250 := Rp.add r216 r249
  have r251 := Rp.mul r183 r183
  have r252 := Rp.mul r198 r198
  have r253 := Rp.up r252
  have r254 := Rp.up r253
  have r255 := Rp.up r254
  have r256 := Rp.up r255
  have r257 := Rp.sub r251 r256
  have r258 := Rp.mul r183 r183
  have r259 := Rp.mul r198 r200
  have r260 := Rp.up r259
  have r261 := Rp.up r260
  have r262 := Rp.up r261
  have r263 := Rp.up r262
  have r264 := Rp.sub r258 r263
  have r265 := Rp.mul r217 r217
  have r266 := Rp.mul (Rp.var (ρ := ρ) ρ) r220
  have r267 := Rp.mul (Rp.var (ρ := ρ) ρ) r220
  have r268 := Rp.mul r266 r267
  have r269 := Rp.mul r225 r240
  have r270 := Rp.mul r230 r244
  have r271 := Rp.sub r269 r270
  have r272 := Rp.mul r222 r271
  have r273 := Rp.mul (Rp.con (ρ := ρ) (2)) r265
  have r274 := Rp.mul r273 r196
  have r275 := Rp.mul r183 r240
  have r276 := Rp.mul r198 r244
  have r277 := Rp.up r276
  have r278 := Rp.up r277
  have r279 := Rp.sub r275 r278
  have r280 := Rp.mul r274 r279
  have r281 := Rp.up r280
  have r282 := Rp.up r281
  have r283 := Rp.up r282
  have r284 := Rp.sub r272 r283
  have r285 := Rp.mul r194 r196
  have r286 := Rp.up r265
  have r287 := Rp.up r286
  have r288 := Rp.up r287
  have r289 := Rp.up r288
  have r290 := Rp.add r289 r268
  have r291 := Rp.mul (Rp.con (ρ := ρ) (4)) r290
  have r292 := Rp.mul r291 r257
  have r293 := Rp.mul (Rp.con (ρ := ρ) (4)) r222
  have r294 := Rp.mul r293 hz
  have r295 := Rp.mul r294 r264
  have r296 := Rp.up r295
  have r297 := Rp.sub r292 r296
  have r298 := Rp.mul r285 r297
  have r299 := Rp.up r298
  have r300 := Rp.add r284 r299
  have r301 := Rp.mul r233 r246
  have r302 := Rp.mul r238 r250
  have r303 := Rp.sub r301 r302
  have r304 := Rp.mul r222 r303
  have r305 := Rp.mul (Rp.con (ρ := ρ) (2)) r268
  have r306 := Rp.mul r305 r196
  have r307 := Rp.mul r183 r246
  have r308 := Rp.mul r198 r250
  have r309 := Rp.up r308
  have r310 := Rp.up r309
  have r311 := Rp.sub r307 r310
  have r312 := Rp.mul r306 r311
  have r313 := Rp.up r304
  have r314 := Rp.add r313 r312
  have r315 := Rp.mul r194 r196
  have r316 := Rp.up r265
  have r317 := Rp.up r316
  have r318 := Rp.up r317
  have r319 := Rp.up r318
  have r320 := Rp.add r319 r268
  have r321 := Rp.mul (Rp.con (ρ := ρ) (4)) r320
  have r322 := Rp.mul r321 r257
  have r323 := Rp.mul (Rp.con (ρ := ρ) (4)) r222
  have r324 := Rp.mul r323 hz
  have r325 := Rp.mul r324 r264
  have r326 := Rp.up r325
  have r327 := Rp.sub r322 r326
  have r328 := Rp.mul r315 r327
  have r329 := Rp.up r328
  have r330 := Rp.up r329
  have r331 := Rp.add r314 r330
  have r332 := Rp.mul r183 r183
  have r333 := Rp.mul r186 r186
  have r334 := Rp.up r265
  have r335 := Rp.up r334
  have r336 := Rp.up r335
  have r337 := Rp.up r336
  have r338 := Rp.add r337 r268
  have r339 := Rp.mul r194 r196
  have r340 := Rp.mul hz hz
  have r341 := Rp.mul r340 hz
  have r342 := Rp.mul r339 r341
  have r343 := Rp.mul (Rp.var (ρ := ρ) M) (Rp.var (ρ := ρ) M)
  have r344 := Rp.mul r343 (Rp.var (ρ := ρ) M)
  have r345 := Rp.mul r344 r333
  have r346 := Rp.up r345
  have r347 := Rp.up r346
  have r348 := Rp.up r347
  have r349 := Rp.up r348
  have r350 := Rp.sub r332 r349
  have r351 := Rp.mul r342 r350
  have r352 := Rp.mul r205 r211
  have r353 := Rp.mul r207 r216
  have r354 := Rp.sub r352 r353
  have r355 := Rp.add r351 r354
  have r356 := Rp.mul r338 r355
  have r357 := Rp.up r265
  have r358 := Rp.up r357
  have r359 := Rp.up r358
  have r360 := Rp.up r359
  have r361 := Rp.sub r268 r360
  have r362 := Rp.mul r196 hz
  have r363 := Rp.mul r183 r211
  have r364 := Rp.mul r200 r216
  have r365 := Rp.up r364
  have r366 := Rp.up r365
  have r367 := Rp.sub r363 r366
  have r368 := Rp.mul r362 r367
  have r369 := Rp.mul r205 r201
  have r370 := Rp.mul r207 r202
  have r371 := Rp.up r370
  have r372 := Rp.up r371
  have r373 := Rp.sub r369 r372
  have r374 := Rp.mul r194 r373
  have r375 := Rp.add r368 r374
  have r376 := Rp.mul r361 r375
  have r377 := Rp.add r356 r376
  have r378 := Rp.mul (Rp.con (ρ := ρ) (8)) r222
  have r379 := Rp.mul r378 r194
  have r380 := Rp.mul r379 r196
  have r381 := Rp.up (Rp.con (ρ := ρ) (2))
  have r382 := Rp.up r381
  have r383 := Rp.sub r197 r382
  have r384 := Rp.mul r383 r332
  have r385 := Rp.mul (Rp.con (ρ := ρ) (2)) r333
  have r386 := Rp.up r385
  have r387 := Rp.up r386
  have r388 := Rp.up r387
  have r389 := Rp.up r388
  have r390 := Rp.up r389
  have r391 := Rp.up r390
  have r392 := Rp.sub r384 r391
  have r393 := Rp.mul he4 r333
  have r394 := Rp.up r393
  have r395 := Rp.up r394
  have r396 := Rp.up r395
  have r397 := Rp.up r396
  have r398 := Rp.add r392 r397
  have r399 := Rp.mul r380 r398
  have r400 := Rp.up r399
  have r401 := Rp.up r400
  have r402 := Rp.up r401
  have r403 := Rp.sub r377 r402
  have r404 := Rp.mul hsk hsk
  have r405 := Rp.mul r404 r404
  have r406 := Rp.mul (Rp.con (ρ := ρ) (4)) r405
  have r407 := Rp.mul (Rp.var (ρ := ρ) ρ) (Rp.var (ρ := ρ) ρ)
  have r408 := Rp.mul r406 r407
  have r409 := Rp.mul r408 r178
  have r410 := Rp.up (Rp.var (ρ := ρ) s)
  have r411 := Rp.up r410
  have r412 := Rp.sub hs1 r411
  have r413 := Rp.sub (Rp.var (ρ := ρ) s) r1
  have r414 := Rp.mul (Rp.var (ρ := ρ) ρ) (Rp.var (ρ := ρ) ρ)
  have r415 := Rp.mul r412 r412
  have r416 := Rp.mul r414 r415
  have r417 := Rp.mul r416 r300
  have r418 := Rp.mul r412 r413
  have r419 := Rp.mul (Rp.var (ρ := ρ) ρ) r418
  have r420 := Rp.mul r419 r403
  have r421 := Rp.add r417 r420
  have r422 := Rp.mul r413 r413
  have r423 := Rp.mul r422 r331
  have r424 := Rp.up r423
  have r425 := Rp.up r424
  have r426 := Rp.up r425
  have r427 := Rp.add r421 r426
  have r428 := Rp.up r409
  have r429 := Rp.sub r428 r427
  have r430 := Rp.sub r1 (Rp.var (ρ := ρ) t)
  obtain ⟨x, x0, x1, x2, x3, x4, x5, x6⟩ : ∃ x : Fin 7 → ℝ, x 0 = s ∧ x 1 = t ∧ x 2 = ρ ∧ x 3 = M ∧ x 4 = Q ∧ x 5 = c ∧ x 6 = b := ⟨![s, t, ρ, M, Q, c, b], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have key := z_Dec x
  simp only [id_Dec, E.ev, x0, x1, x2, x3, x4, x5, x6] at key
  have e := r429.symm.trans key
  have e' := (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ h0)
  simp only [Int.cast_ofNat, Int.cast_one, Int.cast_neg] at e'
  unfold p16 qq0 qq1 qq2
  linear_combination e'
end Ring5
