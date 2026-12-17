import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 300000 through 307499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_10000 : window 10000 5 := by decide +kernel
private theorem sub_10005 : window 10005 5 := by decide +kernel
private theorem sub_10010 : window 10010 5 := by decide +kernel
private theorem sub_10015 : window 10015 5 := by decide +kernel
private theorem sub_10020 : window 10020 5 := by decide +kernel
private theorem sub_10025 : window 10025 5 := by decide +kernel
private theorem sub_10030 : window 10030 5 := by decide +kernel
private theorem sub_10035 : window 10035 5 := by decide +kernel
private theorem sub_10040 : window 10040 5 := by decide +kernel
private theorem sub_10045 : window 10045 5 := by decide +kernel
private theorem sub_10050 : window 10050 5 := by decide +kernel
private theorem sub_10055 : window 10055 5 := by decide +kernel
private theorem sub_10060 : window 10060 5 := by decide +kernel
private theorem sub_10065 : window 10065 5 := by decide +kernel
private theorem sub_10070 : window 10070 5 := by decide +kernel
private theorem sub_10075 : window 10075 5 := by decide +kernel
private theorem sub_10080 : window 10080 5 := by decide +kernel
private theorem sub_10085 : window 10085 5 := by decide +kernel
private theorem sub_10090 : window 10090 5 := by decide +kernel
private theorem sub_10095 : window 10095 5 := by decide +kernel
private theorem sub_10100 : window 10100 5 := by decide +kernel
private theorem sub_10105 : window 10105 5 := by decide +kernel
private theorem sub_10110 : window 10110 5 := by decide +kernel
private theorem sub_10115 : window 10115 5 := by decide +kernel
private theorem sub_10120 : window 10120 5 := by decide +kernel
private theorem sub_10125 : window 10125 5 := by decide +kernel
private theorem sub_10130 : window 10130 5 := by decide +kernel
private theorem sub_10135 : window 10135 5 := by decide +kernel
private theorem sub_10140 : window 10140 5 := by decide +kernel
private theorem sub_10145 : window 10145 5 := by decide +kernel
private theorem sub_10150 : window 10150 5 := by decide +kernel
private theorem sub_10155 : window 10155 5 := by decide +kernel
private theorem sub_10160 : window 10160 5 := by decide +kernel
private theorem sub_10165 : window 10165 5 := by decide +kernel
private theorem sub_10170 : window 10170 5 := by decide +kernel
private theorem sub_10175 : window 10175 5 := by decide +kernel
private theorem sub_10180 : window 10180 5 := by decide +kernel
private theorem sub_10185 : window 10185 5 := by decide +kernel
private theorem sub_10190 : window 10190 5 := by decide +kernel
private theorem sub_10195 : window 10195 5 := by decide +kernel
private theorem sub_10200 : window 10200 5 := by decide +kernel
private theorem sub_10205 : window 10205 5 := by decide +kernel
private theorem sub_10210 : window 10210 5 := by decide +kernel
private theorem sub_10215 : window 10215 5 := by decide +kernel
private theorem sub_10220 : window 10220 5 := by decide +kernel
private theorem sub_10225 : window 10225 5 := by decide +kernel
private theorem sub_10230 : window 10230 5 := by decide +kernel
private theorem sub_10235 : window 10235 5 := by decide +kernel
private theorem sub_10240 : window 10240 5 := by decide +kernel
private theorem sub_10245 : window 10245 5 := by decide +kernel

theorem sweep_40 : window 10000 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_10000 (window.add sub_10005 sub_10010))
    (window.add sub_10015 (window.add sub_10020 sub_10025)))
    (window.add (window.add sub_10030 (window.add sub_10035 sub_10040))
    (window.add sub_10045 (window.add sub_10050 sub_10055))))
    (window.add (window.add (window.add sub_10060 (window.add sub_10065 sub_10070))
    (window.add sub_10075 (window.add sub_10080 sub_10085)))
    (window.add (window.add sub_10090 (window.add sub_10095 sub_10100))
    (window.add (window.add sub_10105 sub_10110)
    (window.add sub_10115 sub_10120)))))
    (window.add (window.add (window.add (window.add sub_10125 (window.add sub_10130 sub_10135))
    (window.add sub_10140 (window.add sub_10145 sub_10150)))
    (window.add (window.add sub_10155 (window.add sub_10160 sub_10165))
    (window.add sub_10170 (window.add sub_10175 sub_10180))))
    (window.add (window.add (window.add sub_10185 (window.add sub_10190 sub_10195))
    (window.add sub_10200 (window.add sub_10205 sub_10210)))
    (window.add (window.add sub_10215 (window.add sub_10220 sub_10225))
    (window.add (window.add sub_10230 sub_10235)
    (window.add sub_10240 sub_10245))))))

end A211384AP19
#print axioms A211384AP19.sweep_40
