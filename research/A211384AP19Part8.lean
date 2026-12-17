import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 60000 through 67499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_2000 : window 2000 5 := by decide +kernel
private theorem sub_2005 : window 2005 5 := by decide +kernel
private theorem sub_2010 : window 2010 5 := by decide +kernel
private theorem sub_2015 : window 2015 5 := by decide +kernel
private theorem sub_2020 : window 2020 5 := by decide +kernel
private theorem sub_2025 : window 2025 5 := by decide +kernel
private theorem sub_2030 : window 2030 5 := by decide +kernel
private theorem sub_2035 : window 2035 5 := by decide +kernel
private theorem sub_2040 : window 2040 5 := by decide +kernel
private theorem sub_2045 : window 2045 5 := by decide +kernel
private theorem sub_2050 : window 2050 5 := by decide +kernel
private theorem sub_2055 : window 2055 5 := by decide +kernel
private theorem sub_2060 : window 2060 5 := by decide +kernel
private theorem sub_2065 : window 2065 5 := by decide +kernel
private theorem sub_2070 : window 2070 5 := by decide +kernel
private theorem sub_2075 : window 2075 5 := by decide +kernel
private theorem sub_2080 : window 2080 5 := by decide +kernel
private theorem sub_2085 : window 2085 5 := by decide +kernel
private theorem sub_2090 : window 2090 5 := by decide +kernel
private theorem sub_2095 : window 2095 5 := by decide +kernel
private theorem sub_2100 : window 2100 5 := by decide +kernel
private theorem sub_2105 : window 2105 5 := by decide +kernel
private theorem sub_2110 : window 2110 5 := by decide +kernel
private theorem sub_2115 : window 2115 5 := by decide +kernel
private theorem sub_2120 : window 2120 5 := by decide +kernel
private theorem sub_2125 : window 2125 5 := by decide +kernel
private theorem sub_2130 : window 2130 5 := by decide +kernel
private theorem sub_2135 : window 2135 5 := by decide +kernel
private theorem sub_2140 : window 2140 5 := by decide +kernel
private theorem sub_2145 : window 2145 5 := by decide +kernel
private theorem sub_2150 : window 2150 5 := by decide +kernel
private theorem sub_2155 : window 2155 5 := by decide +kernel
private theorem sub_2160 : window 2160 5 := by decide +kernel
private theorem sub_2165 : window 2165 5 := by decide +kernel
private theorem sub_2170 : window 2170 5 := by decide +kernel
private theorem sub_2175 : window 2175 5 := by decide +kernel
private theorem sub_2180 : window 2180 5 := by decide +kernel
private theorem sub_2185 : window 2185 5 := by decide +kernel
private theorem sub_2190 : window 2190 5 := by decide +kernel
private theorem sub_2195 : window 2195 5 := by decide +kernel
private theorem sub_2200 : window 2200 5 := by decide +kernel
private theorem sub_2205 : window 2205 5 := by decide +kernel
private theorem sub_2210 : window 2210 5 := by decide +kernel
private theorem sub_2215 : window 2215 5 := by decide +kernel
private theorem sub_2220 : window 2220 5 := by decide +kernel
private theorem sub_2225 : window 2225 5 := by decide +kernel
private theorem sub_2230 : window 2230 5 := by decide +kernel
private theorem sub_2235 : window 2235 5 := by decide +kernel
private theorem sub_2240 : window 2240 5 := by decide +kernel
private theorem sub_2245 : window 2245 5 := by decide +kernel

theorem sweep_8 : window 2000 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_2000 (window.add sub_2005 sub_2010))
    (window.add sub_2015 (window.add sub_2020 sub_2025)))
    (window.add (window.add sub_2030 (window.add sub_2035 sub_2040))
    (window.add sub_2045 (window.add sub_2050 sub_2055))))
    (window.add (window.add (window.add sub_2060 (window.add sub_2065 sub_2070))
    (window.add sub_2075 (window.add sub_2080 sub_2085)))
    (window.add (window.add sub_2090 (window.add sub_2095 sub_2100))
    (window.add (window.add sub_2105 sub_2110)
    (window.add sub_2115 sub_2120)))))
    (window.add (window.add (window.add (window.add sub_2125 (window.add sub_2130 sub_2135))
    (window.add sub_2140 (window.add sub_2145 sub_2150)))
    (window.add (window.add sub_2155 (window.add sub_2160 sub_2165))
    (window.add sub_2170 (window.add sub_2175 sub_2180))))
    (window.add (window.add (window.add sub_2185 (window.add sub_2190 sub_2195))
    (window.add sub_2200 (window.add sub_2205 sub_2210)))
    (window.add (window.add sub_2215 (window.add sub_2220 sub_2225))
    (window.add (window.add sub_2230 sub_2235)
    (window.add sub_2240 sub_2245))))))

end A211384AP19
#print axioms A211384AP19.sweep_8
