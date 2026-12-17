import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 330000 through 337499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_11000 : window 11000 5 := by decide +kernel
private theorem sub_11005 : window 11005 5 := by decide +kernel
private theorem sub_11010 : window 11010 5 := by decide +kernel
private theorem sub_11015 : window 11015 5 := by decide +kernel
private theorem sub_11020 : window 11020 5 := by decide +kernel
private theorem sub_11025 : window 11025 5 := by decide +kernel
private theorem sub_11030 : window 11030 5 := by decide +kernel
private theorem sub_11035 : window 11035 5 := by decide +kernel
private theorem sub_11040 : window 11040 5 := by decide +kernel
private theorem sub_11045 : window 11045 5 := by decide +kernel
private theorem sub_11050 : window 11050 5 := by decide +kernel
private theorem sub_11055 : window 11055 5 := by decide +kernel
private theorem sub_11060 : window 11060 5 := by decide +kernel
private theorem sub_11065 : window 11065 5 := by decide +kernel
private theorem sub_11070 : window 11070 5 := by decide +kernel
private theorem sub_11075 : window 11075 5 := by decide +kernel
private theorem sub_11080 : window 11080 5 := by decide +kernel
private theorem sub_11085 : window 11085 5 := by decide +kernel
private theorem sub_11090 : window 11090 5 := by decide +kernel
private theorem sub_11095 : window 11095 5 := by decide +kernel
private theorem sub_11100 : window 11100 5 := by decide +kernel
private theorem sub_11105 : window 11105 5 := by decide +kernel
private theorem sub_11110 : window 11110 5 := by decide +kernel
private theorem sub_11115 : window 11115 5 := by decide +kernel
private theorem sub_11120 : window 11120 5 := by decide +kernel
private theorem sub_11125 : window 11125 5 := by decide +kernel
private theorem sub_11130 : window 11130 5 := by decide +kernel
private theorem sub_11135 : window 11135 5 := by decide +kernel
private theorem sub_11140 : window 11140 5 := by decide +kernel
private theorem sub_11145 : window 11145 5 := by decide +kernel
private theorem sub_11150 : window 11150 5 := by decide +kernel
private theorem sub_11155 : window 11155 5 := by decide +kernel
private theorem sub_11160 : window 11160 5 := by decide +kernel
private theorem sub_11165 : window 11165 5 := by decide +kernel
private theorem sub_11170 : window 11170 5 := by decide +kernel
private theorem sub_11175 : window 11175 5 := by decide +kernel
private theorem sub_11180 : window 11180 5 := by decide +kernel
private theorem sub_11185 : window 11185 5 := by decide +kernel
private theorem sub_11190 : window 11190 5 := by decide +kernel
private theorem sub_11195 : window 11195 5 := by decide +kernel
private theorem sub_11200 : window 11200 5 := by decide +kernel
private theorem sub_11205 : window 11205 5 := by decide +kernel
private theorem sub_11210 : window 11210 5 := by decide +kernel
private theorem sub_11215 : window 11215 5 := by decide +kernel
private theorem sub_11220 : window 11220 5 := by decide +kernel
private theorem sub_11225 : window 11225 5 := by decide +kernel
private theorem sub_11230 : window 11230 5 := by decide +kernel
private theorem sub_11235 : window 11235 5 := by decide +kernel
private theorem sub_11240 : window 11240 5 := by decide +kernel
private theorem sub_11245 : window 11245 5 := by decide +kernel

theorem sweep_44 : window 11000 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_11000 (window.add sub_11005 sub_11010))
    (window.add sub_11015 (window.add sub_11020 sub_11025)))
    (window.add (window.add sub_11030 (window.add sub_11035 sub_11040))
    (window.add sub_11045 (window.add sub_11050 sub_11055))))
    (window.add (window.add (window.add sub_11060 (window.add sub_11065 sub_11070))
    (window.add sub_11075 (window.add sub_11080 sub_11085)))
    (window.add (window.add sub_11090 (window.add sub_11095 sub_11100))
    (window.add (window.add sub_11105 sub_11110)
    (window.add sub_11115 sub_11120)))))
    (window.add (window.add (window.add (window.add sub_11125 (window.add sub_11130 sub_11135))
    (window.add sub_11140 (window.add sub_11145 sub_11150)))
    (window.add (window.add sub_11155 (window.add sub_11160 sub_11165))
    (window.add sub_11170 (window.add sub_11175 sub_11180))))
    (window.add (window.add (window.add sub_11185 (window.add sub_11190 sub_11195))
    (window.add sub_11200 (window.add sub_11205 sub_11210)))
    (window.add (window.add sub_11215 (window.add sub_11220 sub_11225))
    (window.add (window.add sub_11230 sub_11235)
    (window.add sub_11240 sub_11245))))))

end A211384AP19
#print axioms A211384AP19.sweep_44
