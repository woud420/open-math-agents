import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 388608 through 480767
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_1012 : window 1012 8 1624700000 := by decide +kernel
private theorem piece_1020 : window 1020 8 1624700000 := by decide +kernel
private theorem piece_1028 : window 1028 8 1624700000 := by decide +kernel
private theorem piece_1036 : window 1036 8 1624700000 := by decide +kernel
private theorem piece_1044 : window 1044 8 1624700000 := by decide +kernel
private theorem piece_1052 : window 1052 8 1624700000 := by decide +kernel
private theorem piece_1060 : window 1060 8 1624700000 := by decide +kernel
private theorem piece_1068 : window 1068 8 1624700000 := by decide +kernel
private theorem piece_1076 : window 1076 8 1624700000 := by decide +kernel
private theorem piece_1084 : window 1084 8 1624700000 := by decide +kernel
private theorem piece_1092 : window 1092 8 1624700000 := by decide +kernel
private theorem piece_1100 : window 1100 8 1624700000 := by decide +kernel
private theorem piece_1108 : window 1108 8 1624700000 := by decide +kernel
private theorem piece_1116 : window 1116 8 1624700000 := by decide +kernel
private theorem piece_1124 : window 1124 8 1624700000 := by decide +kernel
private theorem piece_1132 : window 1132 8 1624700000 := by decide +kernel
private theorem piece_1140 : window 1140 8 1624700000 := by decide +kernel
private theorem piece_1148 : window 1148 8 1624700000 := by decide +kernel
private theorem piece_1156 : window 1156 8 1624700000 := by decide +kernel
private theorem piece_1164 : window 1164 8 1624700000 := by decide +kernel
private theorem piece_1172 : window 1172 8 1624700000 := by decide +kernel
private theorem piece_1180 : window 1180 8 1624700000 := by decide +kernel
private theorem piece_1188 : window 1188 8 1624700000 := by decide +kernel
private theorem piece_1196 : window 1196 8 1624700000 := by decide +kernel
private theorem piece_1204 : window 1204 8 1624700000 := by decide +kernel
private theorem piece_1212 : window 1212 8 1624700000 := by decide +kernel
private theorem piece_1220 : window 1220 8 1624700000 := by decide +kernel
private theorem piece_1228 : window 1228 8 1624700000 := by decide +kernel
private theorem piece_1236 : window 1236 8 1624700000 := by decide +kernel
private theorem piece_1244 : window 1244 8 1624700000 := by decide +kernel

theorem strip_1012 : window 1012 240 1624700000 :=
  (window.add (window.add (window.add (window.add piece_1012 (window.add piece_1020 piece_1028))
    (window.add (window.add piece_1036 piece_1044)
    (window.add piece_1052 piece_1060)))
    (window.add (window.add (window.add piece_1068 piece_1076)
    (window.add piece_1084 piece_1092))
    (window.add (window.add piece_1100 piece_1108)
    (window.add piece_1116 piece_1124))))
    (window.add (window.add (window.add piece_1132 (window.add piece_1140 piece_1148))
    (window.add (window.add piece_1156 piece_1164)
    (window.add piece_1172 piece_1180)))
    (window.add (window.add (window.add piece_1188 piece_1196)
    (window.add piece_1204 piece_1212))
    (window.add (window.add piece_1220 piece_1228)
    (window.add piece_1236 piece_1244)))))

end A211384Bit19
#print axioms A211384Bit19.strip_1012
