import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 90000 through 97499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_3000 : window 3000 5 := by decide +kernel
private theorem sub_3005 : window 3005 5 := by decide +kernel
private theorem sub_3010 : window 3010 5 := by decide +kernel
private theorem sub_3015 : window 3015 5 := by decide +kernel
private theorem sub_3020 : window 3020 5 := by decide +kernel
private theorem sub_3025 : window 3025 5 := by decide +kernel
private theorem sub_3030 : window 3030 5 := by decide +kernel
private theorem sub_3035 : window 3035 5 := by decide +kernel
private theorem sub_3040 : window 3040 5 := by decide +kernel
private theorem sub_3045 : window 3045 5 := by decide +kernel
private theorem sub_3050 : window 3050 5 := by decide +kernel
private theorem sub_3055 : window 3055 5 := by decide +kernel
private theorem sub_3060 : window 3060 5 := by decide +kernel
private theorem sub_3065 : window 3065 5 := by decide +kernel
private theorem sub_3070 : window 3070 5 := by decide +kernel
private theorem sub_3075 : window 3075 5 := by decide +kernel
private theorem sub_3080 : window 3080 5 := by decide +kernel
private theorem sub_3085 : window 3085 5 := by decide +kernel
private theorem sub_3090 : window 3090 5 := by decide +kernel
private theorem sub_3095 : window 3095 5 := by decide +kernel
private theorem sub_3100 : window 3100 5 := by decide +kernel
private theorem sub_3105 : window 3105 5 := by decide +kernel
private theorem sub_3110 : window 3110 5 := by decide +kernel
private theorem sub_3115 : window 3115 5 := by decide +kernel
private theorem sub_3120 : window 3120 5 := by decide +kernel
private theorem sub_3125 : window 3125 5 := by decide +kernel
private theorem sub_3130 : window 3130 5 := by decide +kernel
private theorem sub_3135 : window 3135 5 := by decide +kernel
private theorem sub_3140 : window 3140 5 := by decide +kernel
private theorem sub_3145 : window 3145 5 := by decide +kernel
private theorem sub_3150 : window 3150 5 := by decide +kernel
private theorem sub_3155 : window 3155 5 := by decide +kernel
private theorem sub_3160 : window 3160 5 := by decide +kernel
private theorem sub_3165 : window 3165 5 := by decide +kernel
private theorem sub_3170 : window 3170 5 := by decide +kernel
private theorem sub_3175 : window 3175 5 := by decide +kernel
private theorem sub_3180 : window 3180 5 := by decide +kernel
private theorem sub_3185 : window 3185 5 := by decide +kernel
private theorem sub_3190 : window 3190 5 := by decide +kernel
private theorem sub_3195 : window 3195 5 := by decide +kernel
private theorem sub_3200 : window 3200 5 := by decide +kernel
private theorem sub_3205 : window 3205 5 := by decide +kernel
private theorem sub_3210 : window 3210 5 := by decide +kernel
private theorem sub_3215 : window 3215 5 := by decide +kernel
private theorem sub_3220 : window 3220 5 := by decide +kernel
private theorem sub_3225 : window 3225 5 := by decide +kernel
private theorem sub_3230 : window 3230 5 := by decide +kernel
private theorem sub_3235 : window 3235 5 := by decide +kernel
private theorem sub_3240 : window 3240 5 := by decide +kernel
private theorem sub_3245 : window 3245 5 := by decide +kernel

theorem sweep_12 : window 3000 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_3000 (window.add sub_3005 sub_3010))
    (window.add sub_3015 (window.add sub_3020 sub_3025)))
    (window.add (window.add sub_3030 (window.add sub_3035 sub_3040))
    (window.add sub_3045 (window.add sub_3050 sub_3055))))
    (window.add (window.add (window.add sub_3060 (window.add sub_3065 sub_3070))
    (window.add sub_3075 (window.add sub_3080 sub_3085)))
    (window.add (window.add sub_3090 (window.add sub_3095 sub_3100))
    (window.add (window.add sub_3105 sub_3110)
    (window.add sub_3115 sub_3120)))))
    (window.add (window.add (window.add (window.add sub_3125 (window.add sub_3130 sub_3135))
    (window.add sub_3140 (window.add sub_3145 sub_3150)))
    (window.add (window.add sub_3155 (window.add sub_3160 sub_3165))
    (window.add sub_3170 (window.add sub_3175 sub_3180))))
    (window.add (window.add (window.add sub_3185 (window.add sub_3190 sub_3195))
    (window.add sub_3200 (window.add sub_3205 sub_3210)))
    (window.add (window.add sub_3215 (window.add sub_3220 sub_3225))
    (window.add (window.add sub_3230 sub_3235)
    (window.add sub_3240 sub_3245))))))

end A211384AP19
#print axioms A211384AP19.sweep_12
