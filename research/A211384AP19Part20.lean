import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 150000 through 157499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_5000 : window 5000 5 := by decide +kernel
private theorem sub_5005 : window 5005 5 := by decide +kernel
private theorem sub_5010 : window 5010 5 := by decide +kernel
private theorem sub_5015 : window 5015 5 := by decide +kernel
private theorem sub_5020 : window 5020 5 := by decide +kernel
private theorem sub_5025 : window 5025 5 := by decide +kernel
private theorem sub_5030 : window 5030 5 := by decide +kernel
private theorem sub_5035 : window 5035 5 := by decide +kernel
private theorem sub_5040 : window 5040 5 := by decide +kernel
private theorem sub_5045 : window 5045 5 := by decide +kernel
private theorem sub_5050 : window 5050 5 := by decide +kernel
private theorem sub_5055 : window 5055 5 := by decide +kernel
private theorem sub_5060 : window 5060 5 := by decide +kernel
private theorem sub_5065 : window 5065 5 := by decide +kernel
private theorem sub_5070 : window 5070 5 := by decide +kernel
private theorem sub_5075 : window 5075 5 := by decide +kernel
private theorem sub_5080 : window 5080 5 := by decide +kernel
private theorem sub_5085 : window 5085 5 := by decide +kernel
private theorem sub_5090 : window 5090 5 := by decide +kernel
private theorem sub_5095 : window 5095 5 := by decide +kernel
private theorem sub_5100 : window 5100 5 := by decide +kernel
private theorem sub_5105 : window 5105 5 := by decide +kernel
private theorem sub_5110 : window 5110 5 := by decide +kernel
private theorem sub_5115 : window 5115 5 := by decide +kernel
private theorem sub_5120 : window 5120 5 := by decide +kernel
private theorem sub_5125 : window 5125 5 := by decide +kernel
private theorem sub_5130 : window 5130 5 := by decide +kernel
private theorem sub_5135 : window 5135 5 := by decide +kernel
private theorem sub_5140 : window 5140 5 := by decide +kernel
private theorem sub_5145 : window 5145 5 := by decide +kernel
private theorem sub_5150 : window 5150 5 := by decide +kernel
private theorem sub_5155 : window 5155 5 := by decide +kernel
private theorem sub_5160 : window 5160 5 := by decide +kernel
private theorem sub_5165 : window 5165 5 := by decide +kernel
private theorem sub_5170 : window 5170 5 := by decide +kernel
private theorem sub_5175 : window 5175 5 := by decide +kernel
private theorem sub_5180 : window 5180 5 := by decide +kernel
private theorem sub_5185 : window 5185 5 := by decide +kernel
private theorem sub_5190 : window 5190 5 := by decide +kernel
private theorem sub_5195 : window 5195 5 := by decide +kernel
private theorem sub_5200 : window 5200 5 := by decide +kernel
private theorem sub_5205 : window 5205 5 := by decide +kernel
private theorem sub_5210 : window 5210 5 := by decide +kernel
private theorem sub_5215 : window 5215 5 := by decide +kernel
private theorem sub_5220 : window 5220 5 := by decide +kernel
private theorem sub_5225 : window 5225 5 := by decide +kernel
private theorem sub_5230 : window 5230 5 := by decide +kernel
private theorem sub_5235 : window 5235 5 := by decide +kernel
private theorem sub_5240 : window 5240 5 := by decide +kernel
private theorem sub_5245 : window 5245 5 := by decide +kernel

theorem sweep_20 : window 5000 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_5000 (window.add sub_5005 sub_5010))
    (window.add sub_5015 (window.add sub_5020 sub_5025)))
    (window.add (window.add sub_5030 (window.add sub_5035 sub_5040))
    (window.add sub_5045 (window.add sub_5050 sub_5055))))
    (window.add (window.add (window.add sub_5060 (window.add sub_5065 sub_5070))
    (window.add sub_5075 (window.add sub_5080 sub_5085)))
    (window.add (window.add sub_5090 (window.add sub_5095 sub_5100))
    (window.add (window.add sub_5105 sub_5110)
    (window.add sub_5115 sub_5120)))))
    (window.add (window.add (window.add (window.add sub_5125 (window.add sub_5130 sub_5135))
    (window.add sub_5140 (window.add sub_5145 sub_5150)))
    (window.add (window.add sub_5155 (window.add sub_5160 sub_5165))
    (window.add sub_5170 (window.add sub_5175 sub_5180))))
    (window.add (window.add (window.add sub_5185 (window.add sub_5190 sub_5195))
    (window.add sub_5200 (window.add sub_5205 sub_5210)))
    (window.add (window.add sub_5215 (window.add sub_5220 sub_5225))
    (window.add (window.add sub_5230 sub_5235)
    (window.add sub_5240 sub_5245))))))

end A211384AP19
#print axioms A211384AP19.sweep_20
