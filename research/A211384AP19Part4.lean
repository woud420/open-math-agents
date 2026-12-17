import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 30000 through 37499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_1000 : window 1000 5 := by decide +kernel
private theorem sub_1005 : window 1005 5 := by decide +kernel
private theorem sub_1010 : window 1010 5 := by decide +kernel
private theorem sub_1015 : window 1015 5 := by decide +kernel
private theorem sub_1020 : window 1020 5 := by decide +kernel
private theorem sub_1025 : window 1025 5 := by decide +kernel
private theorem sub_1030 : window 1030 5 := by decide +kernel
private theorem sub_1035 : window 1035 5 := by decide +kernel
private theorem sub_1040 : window 1040 5 := by decide +kernel
private theorem sub_1045 : window 1045 5 := by decide +kernel
private theorem sub_1050 : window 1050 5 := by decide +kernel
private theorem sub_1055 : window 1055 5 := by decide +kernel
private theorem sub_1060 : window 1060 5 := by decide +kernel
private theorem sub_1065 : window 1065 5 := by decide +kernel
private theorem sub_1070 : window 1070 5 := by decide +kernel
private theorem sub_1075 : window 1075 5 := by decide +kernel
private theorem sub_1080 : window 1080 5 := by decide +kernel
private theorem sub_1085 : window 1085 5 := by decide +kernel
private theorem sub_1090 : window 1090 5 := by decide +kernel
private theorem sub_1095 : window 1095 5 := by decide +kernel
private theorem sub_1100 : window 1100 5 := by decide +kernel
private theorem sub_1105 : window 1105 5 := by decide +kernel
private theorem sub_1110 : window 1110 5 := by decide +kernel
private theorem sub_1115 : window 1115 5 := by decide +kernel
private theorem sub_1120 : window 1120 5 := by decide +kernel
private theorem sub_1125 : window 1125 5 := by decide +kernel
private theorem sub_1130 : window 1130 5 := by decide +kernel
private theorem sub_1135 : window 1135 5 := by decide +kernel
private theorem sub_1140 : window 1140 5 := by decide +kernel
private theorem sub_1145 : window 1145 5 := by decide +kernel
private theorem sub_1150 : window 1150 5 := by decide +kernel
private theorem sub_1155 : window 1155 5 := by decide +kernel
private theorem sub_1160 : window 1160 5 := by decide +kernel
private theorem sub_1165 : window 1165 5 := by decide +kernel
private theorem sub_1170 : window 1170 5 := by decide +kernel
private theorem sub_1175 : window 1175 5 := by decide +kernel
private theorem sub_1180 : window 1180 5 := by decide +kernel
private theorem sub_1185 : window 1185 5 := by decide +kernel
private theorem sub_1190 : window 1190 5 := by decide +kernel
private theorem sub_1195 : window 1195 5 := by decide +kernel
private theorem sub_1200 : window 1200 5 := by decide +kernel
private theorem sub_1205 : window 1205 5 := by decide +kernel
private theorem sub_1210 : window 1210 5 := by decide +kernel
private theorem sub_1215 : window 1215 5 := by decide +kernel
private theorem sub_1220 : window 1220 5 := by decide +kernel
private theorem sub_1225 : window 1225 5 := by decide +kernel
private theorem sub_1230 : window 1230 5 := by decide +kernel
private theorem sub_1235 : window 1235 5 := by decide +kernel
private theorem sub_1240 : window 1240 5 := by decide +kernel
private theorem sub_1245 : window 1245 5 := by decide +kernel

theorem sweep_4 : window 1000 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_1000 (window.add sub_1005 sub_1010))
    (window.add sub_1015 (window.add sub_1020 sub_1025)))
    (window.add (window.add sub_1030 (window.add sub_1035 sub_1040))
    (window.add sub_1045 (window.add sub_1050 sub_1055))))
    (window.add (window.add (window.add sub_1060 (window.add sub_1065 sub_1070))
    (window.add sub_1075 (window.add sub_1080 sub_1085)))
    (window.add (window.add sub_1090 (window.add sub_1095 sub_1100))
    (window.add (window.add sub_1105 sub_1110)
    (window.add sub_1115 sub_1120)))))
    (window.add (window.add (window.add (window.add sub_1125 (window.add sub_1130 sub_1135))
    (window.add sub_1140 (window.add sub_1145 sub_1150)))
    (window.add (window.add sub_1155 (window.add sub_1160 sub_1165))
    (window.add sub_1170 (window.add sub_1175 sub_1180))))
    (window.add (window.add (window.add sub_1185 (window.add sub_1190 sub_1195))
    (window.add sub_1200 (window.add sub_1205 sub_1210)))
    (window.add (window.add sub_1215 (window.add sub_1220 sub_1225))
    (window.add (window.add sub_1230 sub_1235)
    (window.add sub_1240 sub_1245))))))

end A211384AP19
#print axioms A211384AP19.sweep_4
