import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 240000 through 247499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_8000 : window 8000 5 := by decide +kernel
private theorem sub_8005 : window 8005 5 := by decide +kernel
private theorem sub_8010 : window 8010 5 := by decide +kernel
private theorem sub_8015 : window 8015 5 := by decide +kernel
private theorem sub_8020 : window 8020 5 := by decide +kernel
private theorem sub_8025 : window 8025 5 := by decide +kernel
private theorem sub_8030 : window 8030 5 := by decide +kernel
private theorem sub_8035 : window 8035 5 := by decide +kernel
private theorem sub_8040 : window 8040 5 := by decide +kernel
private theorem sub_8045 : window 8045 5 := by decide +kernel
private theorem sub_8050 : window 8050 5 := by decide +kernel
private theorem sub_8055 : window 8055 5 := by decide +kernel
private theorem sub_8060 : window 8060 5 := by decide +kernel
private theorem sub_8065 : window 8065 5 := by decide +kernel
private theorem sub_8070 : window 8070 5 := by decide +kernel
private theorem sub_8075 : window 8075 5 := by decide +kernel
private theorem sub_8080 : window 8080 5 := by decide +kernel
private theorem sub_8085 : window 8085 5 := by decide +kernel
private theorem sub_8090 : window 8090 5 := by decide +kernel
private theorem sub_8095 : window 8095 5 := by decide +kernel
private theorem sub_8100 : window 8100 5 := by decide +kernel
private theorem sub_8105 : window 8105 5 := by decide +kernel
private theorem sub_8110 : window 8110 5 := by decide +kernel
private theorem sub_8115 : window 8115 5 := by decide +kernel
private theorem sub_8120 : window 8120 5 := by decide +kernel
private theorem sub_8125 : window 8125 5 := by decide +kernel
private theorem sub_8130 : window 8130 5 := by decide +kernel
private theorem sub_8135 : window 8135 5 := by decide +kernel
private theorem sub_8140 : window 8140 5 := by decide +kernel
private theorem sub_8145 : window 8145 5 := by decide +kernel
private theorem sub_8150 : window 8150 5 := by decide +kernel
private theorem sub_8155 : window 8155 5 := by decide +kernel
private theorem sub_8160 : window 8160 5 := by decide +kernel
private theorem sub_8165 : window 8165 5 := by decide +kernel
private theorem sub_8170 : window 8170 5 := by decide +kernel
private theorem sub_8175 : window 8175 5 := by decide +kernel
private theorem sub_8180 : window 8180 5 := by decide +kernel
private theorem sub_8185 : window 8185 5 := by decide +kernel
private theorem sub_8190 : window 8190 5 := by decide +kernel
private theorem sub_8195 : window 8195 5 := by decide +kernel
private theorem sub_8200 : window 8200 5 := by decide +kernel
private theorem sub_8205 : window 8205 5 := by decide +kernel
private theorem sub_8210 : window 8210 5 := by decide +kernel
private theorem sub_8215 : window 8215 5 := by decide +kernel
private theorem sub_8220 : window 8220 5 := by decide +kernel
private theorem sub_8225 : window 8225 5 := by decide +kernel
private theorem sub_8230 : window 8230 5 := by decide +kernel
private theorem sub_8235 : window 8235 5 := by decide +kernel
private theorem sub_8240 : window 8240 5 := by decide +kernel
private theorem sub_8245 : window 8245 5 := by decide +kernel

theorem sweep_32 : window 8000 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_8000 (window.add sub_8005 sub_8010))
    (window.add sub_8015 (window.add sub_8020 sub_8025)))
    (window.add (window.add sub_8030 (window.add sub_8035 sub_8040))
    (window.add sub_8045 (window.add sub_8050 sub_8055))))
    (window.add (window.add (window.add sub_8060 (window.add sub_8065 sub_8070))
    (window.add sub_8075 (window.add sub_8080 sub_8085)))
    (window.add (window.add sub_8090 (window.add sub_8095 sub_8100))
    (window.add (window.add sub_8105 sub_8110)
    (window.add sub_8115 sub_8120)))))
    (window.add (window.add (window.add (window.add sub_8125 (window.add sub_8130 sub_8135))
    (window.add sub_8140 (window.add sub_8145 sub_8150)))
    (window.add (window.add sub_8155 (window.add sub_8160 sub_8165))
    (window.add sub_8170 (window.add sub_8175 sub_8180))))
    (window.add (window.add (window.add sub_8185 (window.add sub_8190 sub_8195))
    (window.add sub_8200 (window.add sub_8205 sub_8210)))
    (window.add (window.add sub_8215 (window.add sub_8220 sub_8225))
    (window.add (window.add sub_8230 sub_8235)
    (window.add sub_8240 sub_8245))))))

end A211384AP19
#print axioms A211384AP19.sweep_32
