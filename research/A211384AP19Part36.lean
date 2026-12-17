import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 270000 through 277499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_9000 : window 9000 5 := by decide +kernel
private theorem sub_9005 : window 9005 5 := by decide +kernel
private theorem sub_9010 : window 9010 5 := by decide +kernel
private theorem sub_9015 : window 9015 5 := by decide +kernel
private theorem sub_9020 : window 9020 5 := by decide +kernel
private theorem sub_9025 : window 9025 5 := by decide +kernel
private theorem sub_9030 : window 9030 5 := by decide +kernel
private theorem sub_9035 : window 9035 5 := by decide +kernel
private theorem sub_9040 : window 9040 5 := by decide +kernel
private theorem sub_9045 : window 9045 5 := by decide +kernel
private theorem sub_9050 : window 9050 5 := by decide +kernel
private theorem sub_9055 : window 9055 5 := by decide +kernel
private theorem sub_9060 : window 9060 5 := by decide +kernel
private theorem sub_9065 : window 9065 5 := by decide +kernel
private theorem sub_9070 : window 9070 5 := by decide +kernel
private theorem sub_9075 : window 9075 5 := by decide +kernel
private theorem sub_9080 : window 9080 5 := by decide +kernel
private theorem sub_9085 : window 9085 5 := by decide +kernel
private theorem sub_9090 : window 9090 5 := by decide +kernel
private theorem sub_9095 : window 9095 5 := by decide +kernel
private theorem sub_9100 : window 9100 5 := by decide +kernel
private theorem sub_9105 : window 9105 5 := by decide +kernel
private theorem sub_9110 : window 9110 5 := by decide +kernel
private theorem sub_9115 : window 9115 5 := by decide +kernel
private theorem sub_9120 : window 9120 5 := by decide +kernel
private theorem sub_9125 : window 9125 5 := by decide +kernel
private theorem sub_9130 : window 9130 5 := by decide +kernel
private theorem sub_9135 : window 9135 5 := by decide +kernel
private theorem sub_9140 : window 9140 5 := by decide +kernel
private theorem sub_9145 : window 9145 5 := by decide +kernel
private theorem sub_9150 : window 9150 5 := by decide +kernel
private theorem sub_9155 : window 9155 5 := by decide +kernel
private theorem sub_9160 : window 9160 5 := by decide +kernel
private theorem sub_9165 : window 9165 5 := by decide +kernel
private theorem sub_9170 : window 9170 5 := by decide +kernel
private theorem sub_9175 : window 9175 5 := by decide +kernel
private theorem sub_9180 : window 9180 5 := by decide +kernel
private theorem sub_9185 : window 9185 5 := by decide +kernel
private theorem sub_9190 : window 9190 5 := by decide +kernel
private theorem sub_9195 : window 9195 5 := by decide +kernel
private theorem sub_9200 : window 9200 5 := by decide +kernel
private theorem sub_9205 : window 9205 5 := by decide +kernel
private theorem sub_9210 : window 9210 5 := by decide +kernel
private theorem sub_9215 : window 9215 5 := by decide +kernel
private theorem sub_9220 : window 9220 5 := by decide +kernel
private theorem sub_9225 : window 9225 5 := by decide +kernel
private theorem sub_9230 : window 9230 5 := by decide +kernel
private theorem sub_9235 : window 9235 5 := by decide +kernel
private theorem sub_9240 : window 9240 5 := by decide +kernel
private theorem sub_9245 : window 9245 5 := by decide +kernel

theorem sweep_36 : window 9000 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_9000 (window.add sub_9005 sub_9010))
    (window.add sub_9015 (window.add sub_9020 sub_9025)))
    (window.add (window.add sub_9030 (window.add sub_9035 sub_9040))
    (window.add sub_9045 (window.add sub_9050 sub_9055))))
    (window.add (window.add (window.add sub_9060 (window.add sub_9065 sub_9070))
    (window.add sub_9075 (window.add sub_9080 sub_9085)))
    (window.add (window.add sub_9090 (window.add sub_9095 sub_9100))
    (window.add (window.add sub_9105 sub_9110)
    (window.add sub_9115 sub_9120)))))
    (window.add (window.add (window.add (window.add sub_9125 (window.add sub_9130 sub_9135))
    (window.add sub_9140 (window.add sub_9145 sub_9150)))
    (window.add (window.add sub_9155 (window.add sub_9160 sub_9165))
    (window.add sub_9170 (window.add sub_9175 sub_9180))))
    (window.add (window.add (window.add sub_9185 (window.add sub_9190 sub_9195))
    (window.add sub_9200 (window.add sub_9205 sub_9210)))
    (window.add (window.add sub_9215 (window.add sub_9220 sub_9225))
    (window.add (window.add sub_9230 sub_9235)
    (window.add sub_9240 sub_9245))))))

end A211384AP19
#print axioms A211384AP19.sweep_36
