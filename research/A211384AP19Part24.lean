import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 180000 through 187499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_6000 : window 6000 5 := by decide +kernel
private theorem sub_6005 : window 6005 5 := by decide +kernel
private theorem sub_6010 : window 6010 5 := by decide +kernel
private theorem sub_6015 : window 6015 5 := by decide +kernel
private theorem sub_6020 : window 6020 5 := by decide +kernel
private theorem sub_6025 : window 6025 5 := by decide +kernel
private theorem sub_6030 : window 6030 5 := by decide +kernel
private theorem sub_6035 : window 6035 5 := by decide +kernel
private theorem sub_6040 : window 6040 5 := by decide +kernel
private theorem sub_6045 : window 6045 5 := by decide +kernel
private theorem sub_6050 : window 6050 5 := by decide +kernel
private theorem sub_6055 : window 6055 5 := by decide +kernel
private theorem sub_6060 : window 6060 5 := by decide +kernel
private theorem sub_6065 : window 6065 5 := by decide +kernel
private theorem sub_6070 : window 6070 5 := by decide +kernel
private theorem sub_6075 : window 6075 5 := by decide +kernel
private theorem sub_6080 : window 6080 5 := by decide +kernel
private theorem sub_6085 : window 6085 5 := by decide +kernel
private theorem sub_6090 : window 6090 5 := by decide +kernel
private theorem sub_6095 : window 6095 5 := by decide +kernel
private theorem sub_6100 : window 6100 5 := by decide +kernel
private theorem sub_6105 : window 6105 5 := by decide +kernel
private theorem sub_6110 : window 6110 5 := by decide +kernel
private theorem sub_6115 : window 6115 5 := by decide +kernel
private theorem sub_6120 : window 6120 5 := by decide +kernel
private theorem sub_6125 : window 6125 5 := by decide +kernel
private theorem sub_6130 : window 6130 5 := by decide +kernel
private theorem sub_6135 : window 6135 5 := by decide +kernel
private theorem sub_6140 : window 6140 5 := by decide +kernel
private theorem sub_6145 : window 6145 5 := by decide +kernel
private theorem sub_6150 : window 6150 5 := by decide +kernel
private theorem sub_6155 : window 6155 5 := by decide +kernel
private theorem sub_6160 : window 6160 5 := by decide +kernel
private theorem sub_6165 : window 6165 5 := by decide +kernel
private theorem sub_6170 : window 6170 5 := by decide +kernel
private theorem sub_6175 : window 6175 5 := by decide +kernel
private theorem sub_6180 : window 6180 5 := by decide +kernel
private theorem sub_6185 : window 6185 5 := by decide +kernel
private theorem sub_6190 : window 6190 5 := by decide +kernel
private theorem sub_6195 : window 6195 5 := by decide +kernel
private theorem sub_6200 : window 6200 5 := by decide +kernel
private theorem sub_6205 : window 6205 5 := by decide +kernel
private theorem sub_6210 : window 6210 5 := by decide +kernel
private theorem sub_6215 : window 6215 5 := by decide +kernel
private theorem sub_6220 : window 6220 5 := by decide +kernel
private theorem sub_6225 : window 6225 5 := by decide +kernel
private theorem sub_6230 : window 6230 5 := by decide +kernel
private theorem sub_6235 : window 6235 5 := by decide +kernel
private theorem sub_6240 : window 6240 5 := by decide +kernel
private theorem sub_6245 : window 6245 5 := by decide +kernel

theorem sweep_24 : window 6000 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_6000 (window.add sub_6005 sub_6010))
    (window.add sub_6015 (window.add sub_6020 sub_6025)))
    (window.add (window.add sub_6030 (window.add sub_6035 sub_6040))
    (window.add sub_6045 (window.add sub_6050 sub_6055))))
    (window.add (window.add (window.add sub_6060 (window.add sub_6065 sub_6070))
    (window.add sub_6075 (window.add sub_6080 sub_6085)))
    (window.add (window.add sub_6090 (window.add sub_6095 sub_6100))
    (window.add (window.add sub_6105 sub_6110)
    (window.add sub_6115 sub_6120)))))
    (window.add (window.add (window.add (window.add sub_6125 (window.add sub_6130 sub_6135))
    (window.add sub_6140 (window.add sub_6145 sub_6150)))
    (window.add (window.add sub_6155 (window.add sub_6160 sub_6165))
    (window.add sub_6170 (window.add sub_6175 sub_6180))))
    (window.add (window.add (window.add sub_6185 (window.add sub_6190 sub_6195))
    (window.add sub_6200 (window.add sub_6205 sub_6210)))
    (window.add (window.add sub_6215 (window.add sub_6220 sub_6225))
    (window.add (window.add sub_6230 sub_6235)
    (window.add sub_6240 sub_6245))))))

end A211384AP19
#print axioms A211384AP19.sweep_24
