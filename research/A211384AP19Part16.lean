import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 120000 through 127499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_4000 : window 4000 5 := by decide +kernel
private theorem sub_4005 : window 4005 5 := by decide +kernel
private theorem sub_4010 : window 4010 5 := by decide +kernel
private theorem sub_4015 : window 4015 5 := by decide +kernel
private theorem sub_4020 : window 4020 5 := by decide +kernel
private theorem sub_4025 : window 4025 5 := by decide +kernel
private theorem sub_4030 : window 4030 5 := by decide +kernel
private theorem sub_4035 : window 4035 5 := by decide +kernel
private theorem sub_4040 : window 4040 5 := by decide +kernel
private theorem sub_4045 : window 4045 5 := by decide +kernel
private theorem sub_4050 : window 4050 5 := by decide +kernel
private theorem sub_4055 : window 4055 5 := by decide +kernel
private theorem sub_4060 : window 4060 5 := by decide +kernel
private theorem sub_4065 : window 4065 5 := by decide +kernel
private theorem sub_4070 : window 4070 5 := by decide +kernel
private theorem sub_4075 : window 4075 5 := by decide +kernel
private theorem sub_4080 : window 4080 5 := by decide +kernel
private theorem sub_4085 : window 4085 5 := by decide +kernel
private theorem sub_4090 : window 4090 5 := by decide +kernel
private theorem sub_4095 : window 4095 5 := by decide +kernel
private theorem sub_4100 : window 4100 5 := by decide +kernel
private theorem sub_4105 : window 4105 5 := by decide +kernel
private theorem sub_4110 : window 4110 5 := by decide +kernel
private theorem sub_4115 : window 4115 5 := by decide +kernel
private theorem sub_4120 : window 4120 5 := by decide +kernel
private theorem sub_4125 : window 4125 5 := by decide +kernel
private theorem sub_4130 : window 4130 5 := by decide +kernel
private theorem sub_4135 : window 4135 5 := by decide +kernel
private theorem sub_4140 : window 4140 5 := by decide +kernel
private theorem sub_4145 : window 4145 5 := by decide +kernel
private theorem sub_4150 : window 4150 5 := by decide +kernel
private theorem sub_4155 : window 4155 5 := by decide +kernel
private theorem sub_4160 : window 4160 5 := by decide +kernel
private theorem sub_4165 : window 4165 5 := by decide +kernel
private theorem sub_4170 : window 4170 5 := by decide +kernel
private theorem sub_4175 : window 4175 5 := by decide +kernel
private theorem sub_4180 : window 4180 5 := by decide +kernel
private theorem sub_4185 : window 4185 5 := by decide +kernel
private theorem sub_4190 : window 4190 5 := by decide +kernel
private theorem sub_4195 : window 4195 5 := by decide +kernel
private theorem sub_4200 : window 4200 5 := by decide +kernel
private theorem sub_4205 : window 4205 5 := by decide +kernel
private theorem sub_4210 : window 4210 5 := by decide +kernel
private theorem sub_4215 : window 4215 5 := by decide +kernel
private theorem sub_4220 : window 4220 5 := by decide +kernel
private theorem sub_4225 : window 4225 5 := by decide +kernel
private theorem sub_4230 : window 4230 5 := by decide +kernel
private theorem sub_4235 : window 4235 5 := by decide +kernel
private theorem sub_4240 : window 4240 5 := by decide +kernel
private theorem sub_4245 : window 4245 5 := by decide +kernel

theorem sweep_16 : window 4000 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_4000 (window.add sub_4005 sub_4010))
    (window.add sub_4015 (window.add sub_4020 sub_4025)))
    (window.add (window.add sub_4030 (window.add sub_4035 sub_4040))
    (window.add sub_4045 (window.add sub_4050 sub_4055))))
    (window.add (window.add (window.add sub_4060 (window.add sub_4065 sub_4070))
    (window.add sub_4075 (window.add sub_4080 sub_4085)))
    (window.add (window.add sub_4090 (window.add sub_4095 sub_4100))
    (window.add (window.add sub_4105 sub_4110)
    (window.add sub_4115 sub_4120)))))
    (window.add (window.add (window.add (window.add sub_4125 (window.add sub_4130 sub_4135))
    (window.add sub_4140 (window.add sub_4145 sub_4150)))
    (window.add (window.add sub_4155 (window.add sub_4160 sub_4165))
    (window.add sub_4170 (window.add sub_4175 sub_4180))))
    (window.add (window.add (window.add sub_4185 (window.add sub_4190 sub_4195))
    (window.add sub_4200 (window.add sub_4205 sub_4210)))
    (window.add (window.add sub_4215 (window.add sub_4220 sub_4225))
    (window.add (window.add sub_4230 sub_4235)
    (window.add sub_4240 sub_4245))))))

end A211384AP19
#print axioms A211384AP19.sweep_16
