import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 0 through 7499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_0 : window 0 5 := by decide +kernel
private theorem sub_5 : window 5 5 := by decide +kernel
private theorem sub_10 : window 10 5 := by decide +kernel
private theorem sub_15 : window 15 5 := by decide +kernel
private theorem sub_20 : window 20 5 := by decide +kernel
private theorem sub_25 : window 25 5 := by decide +kernel
private theorem sub_30 : window 30 5 := by decide +kernel
private theorem sub_35 : window 35 5 := by decide +kernel
private theorem sub_40 : window 40 5 := by decide +kernel
private theorem sub_45 : window 45 5 := by decide +kernel
private theorem sub_50 : window 50 5 := by decide +kernel
private theorem sub_55 : window 55 5 := by decide +kernel
private theorem sub_60 : window 60 5 := by decide +kernel
private theorem sub_65 : window 65 5 := by decide +kernel
private theorem sub_70 : window 70 5 := by decide +kernel
private theorem sub_75 : window 75 5 := by decide +kernel
private theorem sub_80 : window 80 5 := by decide +kernel
private theorem sub_85 : window 85 5 := by decide +kernel
private theorem sub_90 : window 90 5 := by decide +kernel
private theorem sub_95 : window 95 5 := by decide +kernel
private theorem sub_100 : window 100 5 := by decide +kernel
private theorem sub_105 : window 105 5 := by decide +kernel
private theorem sub_110 : window 110 5 := by decide +kernel
private theorem sub_115 : window 115 5 := by decide +kernel
private theorem sub_120 : window 120 5 := by decide +kernel
private theorem sub_125 : window 125 5 := by decide +kernel
private theorem sub_130 : window 130 5 := by decide +kernel
private theorem sub_135 : window 135 5 := by decide +kernel
private theorem sub_140 : window 140 5 := by decide +kernel
private theorem sub_145 : window 145 5 := by decide +kernel
private theorem sub_150 : window 150 5 := by decide +kernel
private theorem sub_155 : window 155 5 := by decide +kernel
private theorem sub_160 : window 160 5 := by decide +kernel
private theorem sub_165 : window 165 5 := by decide +kernel
private theorem sub_170 : window 170 5 := by decide +kernel
private theorem sub_175 : window 175 5 := by decide +kernel
private theorem sub_180 : window 180 5 := by decide +kernel
private theorem sub_185 : window 185 5 := by decide +kernel
private theorem sub_190 : window 190 5 := by decide +kernel
private theorem sub_195 : window 195 5 := by decide +kernel
private theorem sub_200 : window 200 5 := by decide +kernel
private theorem sub_205 : window 205 5 := by decide +kernel
private theorem sub_210 : window 210 5 := by decide +kernel
private theorem sub_215 : window 215 5 := by decide +kernel
private theorem sub_220 : window 220 5 := by decide +kernel
private theorem sub_225 : window 225 5 := by decide +kernel
private theorem sub_230 : window 230 5 := by decide +kernel
private theorem sub_235 : window 235 5 := by decide +kernel
private theorem sub_240 : window 240 5 := by decide +kernel
private theorem sub_245 : window 245 5 := by decide +kernel

theorem sweep_0 : window 0 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_0 (window.add sub_5 sub_10))
    (window.add sub_15 (window.add sub_20 sub_25)))
    (window.add (window.add sub_30 (window.add sub_35 sub_40))
    (window.add sub_45 (window.add sub_50 sub_55))))
    (window.add (window.add (window.add sub_60 (window.add sub_65 sub_70))
    (window.add sub_75 (window.add sub_80 sub_85)))
    (window.add (window.add sub_90 (window.add sub_95 sub_100))
    (window.add (window.add sub_105 sub_110)
    (window.add sub_115 sub_120)))))
    (window.add (window.add (window.add (window.add sub_125 (window.add sub_130 sub_135))
    (window.add sub_140 (window.add sub_145 sub_150)))
    (window.add (window.add sub_155 (window.add sub_160 sub_165))
    (window.add sub_170 (window.add sub_175 sub_180))))
    (window.add (window.add (window.add sub_185 (window.add sub_190 sub_195))
    (window.add sub_200 (window.add sub_205 sub_210)))
    (window.add (window.add sub_215 (window.add sub_220 sub_225))
    (window.add (window.add sub_230 sub_235)
    (window.add sub_240 sub_245))))))

end A211384AP19
#print axioms A211384AP19.sweep_0
