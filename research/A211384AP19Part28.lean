import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 210000 through 217499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_7000 : window 7000 5 := by decide +kernel
private theorem sub_7005 : window 7005 5 := by decide +kernel
private theorem sub_7010 : window 7010 5 := by decide +kernel
private theorem sub_7015 : window 7015 5 := by decide +kernel
private theorem sub_7020 : window 7020 5 := by decide +kernel
private theorem sub_7025 : window 7025 5 := by decide +kernel
private theorem sub_7030 : window 7030 5 := by decide +kernel
private theorem sub_7035 : window 7035 5 := by decide +kernel
private theorem sub_7040 : window 7040 5 := by decide +kernel
private theorem sub_7045 : window 7045 5 := by decide +kernel
private theorem sub_7050 : window 7050 5 := by decide +kernel
private theorem sub_7055 : window 7055 5 := by decide +kernel
private theorem sub_7060 : window 7060 5 := by decide +kernel
private theorem sub_7065 : window 7065 5 := by decide +kernel
private theorem sub_7070 : window 7070 5 := by decide +kernel
private theorem sub_7075 : window 7075 5 := by decide +kernel
private theorem sub_7080 : window 7080 5 := by decide +kernel
private theorem sub_7085 : window 7085 5 := by decide +kernel
private theorem sub_7090 : window 7090 5 := by decide +kernel
private theorem sub_7095 : window 7095 5 := by decide +kernel
private theorem sub_7100 : window 7100 5 := by decide +kernel
private theorem sub_7105 : window 7105 5 := by decide +kernel
private theorem sub_7110 : window 7110 5 := by decide +kernel
private theorem sub_7115 : window 7115 5 := by decide +kernel
private theorem sub_7120 : window 7120 5 := by decide +kernel
private theorem sub_7125 : window 7125 5 := by decide +kernel
private theorem sub_7130 : window 7130 5 := by decide +kernel
private theorem sub_7135 : window 7135 5 := by decide +kernel
private theorem sub_7140 : window 7140 5 := by decide +kernel
private theorem sub_7145 : window 7145 5 := by decide +kernel
private theorem sub_7150 : window 7150 5 := by decide +kernel
private theorem sub_7155 : window 7155 5 := by decide +kernel
private theorem sub_7160 : window 7160 5 := by decide +kernel
private theorem sub_7165 : window 7165 5 := by decide +kernel
private theorem sub_7170 : window 7170 5 := by decide +kernel
private theorem sub_7175 : window 7175 5 := by decide +kernel
private theorem sub_7180 : window 7180 5 := by decide +kernel
private theorem sub_7185 : window 7185 5 := by decide +kernel
private theorem sub_7190 : window 7190 5 := by decide +kernel
private theorem sub_7195 : window 7195 5 := by decide +kernel
private theorem sub_7200 : window 7200 5 := by decide +kernel
private theorem sub_7205 : window 7205 5 := by decide +kernel
private theorem sub_7210 : window 7210 5 := by decide +kernel
private theorem sub_7215 : window 7215 5 := by decide +kernel
private theorem sub_7220 : window 7220 5 := by decide +kernel
private theorem sub_7225 : window 7225 5 := by decide +kernel
private theorem sub_7230 : window 7230 5 := by decide +kernel
private theorem sub_7235 : window 7235 5 := by decide +kernel
private theorem sub_7240 : window 7240 5 := by decide +kernel
private theorem sub_7245 : window 7245 5 := by decide +kernel

theorem sweep_28 : window 7000 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_7000 (window.add sub_7005 sub_7010))
    (window.add sub_7015 (window.add sub_7020 sub_7025)))
    (window.add (window.add sub_7030 (window.add sub_7035 sub_7040))
    (window.add sub_7045 (window.add sub_7050 sub_7055))))
    (window.add (window.add (window.add sub_7060 (window.add sub_7065 sub_7070))
    (window.add sub_7075 (window.add sub_7080 sub_7085)))
    (window.add (window.add sub_7090 (window.add sub_7095 sub_7100))
    (window.add (window.add sub_7105 sub_7110)
    (window.add sub_7115 sub_7120)))))
    (window.add (window.add (window.add (window.add sub_7125 (window.add sub_7130 sub_7135))
    (window.add sub_7140 (window.add sub_7145 sub_7150)))
    (window.add (window.add sub_7155 (window.add sub_7160 sub_7165))
    (window.add sub_7170 (window.add sub_7175 sub_7180))))
    (window.add (window.add (window.add sub_7185 (window.add sub_7190 sub_7195))
    (window.add sub_7200 (window.add sub_7205 sub_7210)))
    (window.add (window.add sub_7215 (window.add sub_7220 sub_7225))
    (window.add (window.add sub_7230 sub_7235)
    (window.add sub_7240 sub_7245))))))

end A211384AP19
#print axioms A211384AP19.sweep_28
