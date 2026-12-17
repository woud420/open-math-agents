import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 360000 through 367499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_12000 : window 12000 5 := by decide +kernel
private theorem sub_12005 : window 12005 5 := by decide +kernel
private theorem sub_12010 : window 12010 5 := by decide +kernel
private theorem sub_12015 : window 12015 5 := by decide +kernel
private theorem sub_12020 : window 12020 5 := by decide +kernel
private theorem sub_12025 : window 12025 5 := by decide +kernel
private theorem sub_12030 : window 12030 5 := by decide +kernel
private theorem sub_12035 : window 12035 5 := by decide +kernel
private theorem sub_12040 : window 12040 5 := by decide +kernel
private theorem sub_12045 : window 12045 5 := by decide +kernel
private theorem sub_12050 : window 12050 5 := by decide +kernel
private theorem sub_12055 : window 12055 5 := by decide +kernel
private theorem sub_12060 : window 12060 5 := by decide +kernel
private theorem sub_12065 : window 12065 5 := by decide +kernel
private theorem sub_12070 : window 12070 5 := by decide +kernel
private theorem sub_12075 : window 12075 5 := by decide +kernel
private theorem sub_12080 : window 12080 5 := by decide +kernel
private theorem sub_12085 : window 12085 5 := by decide +kernel
private theorem sub_12090 : window 12090 5 := by decide +kernel
private theorem sub_12095 : window 12095 5 := by decide +kernel
private theorem sub_12100 : window 12100 5 := by decide +kernel
private theorem sub_12105 : window 12105 5 := by decide +kernel
private theorem sub_12110 : window 12110 5 := by decide +kernel
private theorem sub_12115 : window 12115 5 := by decide +kernel
private theorem sub_12120 : window 12120 5 := by decide +kernel
private theorem sub_12125 : window 12125 5 := by decide +kernel
private theorem sub_12130 : window 12130 5 := by decide +kernel
private theorem sub_12135 : window 12135 5 := by decide +kernel
private theorem sub_12140 : window 12140 5 := by decide +kernel
private theorem sub_12145 : window 12145 5 := by decide +kernel
private theorem sub_12150 : window 12150 5 := by decide +kernel
private theorem sub_12155 : window 12155 5 := by decide +kernel
private theorem sub_12160 : window 12160 5 := by decide +kernel
private theorem sub_12165 : window 12165 5 := by decide +kernel
private theorem sub_12170 : window 12170 5 := by decide +kernel
private theorem sub_12175 : window 12175 5 := by decide +kernel
private theorem sub_12180 : window 12180 5 := by decide +kernel
private theorem sub_12185 : window 12185 5 := by decide +kernel
private theorem sub_12190 : window 12190 5 := by decide +kernel
private theorem sub_12195 : window 12195 5 := by decide +kernel
private theorem sub_12200 : window 12200 5 := by decide +kernel
private theorem sub_12205 : window 12205 5 := by decide +kernel
private theorem sub_12210 : window 12210 5 := by decide +kernel
private theorem sub_12215 : window 12215 5 := by decide +kernel
private theorem sub_12220 : window 12220 5 := by decide +kernel
private theorem sub_12225 : window 12225 5 := by decide +kernel
private theorem sub_12230 : window 12230 5 := by decide +kernel
private theorem sub_12235 : window 12235 5 := by decide +kernel
private theorem sub_12240 : window 12240 5 := by decide +kernel
private theorem sub_12245 : window 12245 5 := by decide +kernel

theorem sweep_48 : window 12000 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_12000 (window.add sub_12005 sub_12010))
    (window.add sub_12015 (window.add sub_12020 sub_12025)))
    (window.add (window.add sub_12030 (window.add sub_12035 sub_12040))
    (window.add sub_12045 (window.add sub_12050 sub_12055))))
    (window.add (window.add (window.add sub_12060 (window.add sub_12065 sub_12070))
    (window.add sub_12075 (window.add sub_12080 sub_12085)))
    (window.add (window.add sub_12090 (window.add sub_12095 sub_12100))
    (window.add (window.add sub_12105 sub_12110)
    (window.add sub_12115 sub_12120)))))
    (window.add (window.add (window.add (window.add sub_12125 (window.add sub_12130 sub_12135))
    (window.add sub_12140 (window.add sub_12145 sub_12150)))
    (window.add (window.add sub_12155 (window.add sub_12160 sub_12165))
    (window.add sub_12170 (window.add sub_12175 sub_12180))))
    (window.add (window.add (window.add sub_12185 (window.add sub_12190 sub_12195))
    (window.add sub_12200 (window.add sub_12205 sub_12210)))
    (window.add (window.add sub_12215 (window.add sub_12220 sub_12225))
    (window.add (window.add sub_12230 sub_12235)
    (window.add sub_12240 sub_12245))))))

end A211384AP19
#print axioms A211384AP19.sweep_48
