import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 757248 through 849407
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_1972 : window 1972 8 1624700000 := by decide +kernel
private theorem piece_1980 : window 1980 8 1624700000 := by decide +kernel
private theorem piece_1988 : window 1988 8 1624700000 := by decide +kernel
private theorem piece_1996 : window 1996 8 1624700000 := by decide +kernel
private theorem piece_2004 : window 2004 8 1624700000 := by decide +kernel
private theorem piece_2012 : window 2012 8 1624700000 := by decide +kernel
private theorem piece_2020 : window 2020 8 1624700000 := by decide +kernel
private theorem piece_2028 : window 2028 8 1624700000 := by decide +kernel
private theorem piece_2036 : window 2036 8 1624700000 := by decide +kernel
private theorem piece_2044 : window 2044 8 1624700000 := by decide +kernel
private theorem piece_2052 : window 2052 8 1624700000 := by decide +kernel
private theorem piece_2060 : window 2060 8 1624700000 := by decide +kernel
private theorem piece_2068 : window 2068 8 1624700000 := by decide +kernel
private theorem piece_2076 : window 2076 8 1624700000 := by decide +kernel
private theorem piece_2084 : window 2084 8 1624700000 := by decide +kernel
private theorem piece_2092 : window 2092 8 1624700000 := by decide +kernel
private theorem piece_2100 : window 2100 8 1624700000 := by decide +kernel
private theorem piece_2108 : window 2108 8 1624700000 := by decide +kernel
private theorem piece_2116 : window 2116 8 1624700000 := by decide +kernel
private theorem piece_2124 : window 2124 8 1624700000 := by decide +kernel
private theorem piece_2132 : window 2132 8 1624700000 := by decide +kernel
private theorem piece_2140 : window 2140 8 1624700000 := by decide +kernel
private theorem piece_2148 : window 2148 8 1624700000 := by decide +kernel
private theorem piece_2156 : window 2156 8 1624700000 := by decide +kernel
private theorem piece_2164 : window 2164 8 1624700000 := by decide +kernel
private theorem piece_2172 : window 2172 8 1624700000 := by decide +kernel
private theorem piece_2180 : window 2180 8 1624700000 := by decide +kernel
private theorem piece_2188 : window 2188 8 1624700000 := by decide +kernel
private theorem piece_2196 : window 2196 8 1624700000 := by decide +kernel
private theorem piece_2204 : window 2204 8 1624700000 := by decide +kernel

theorem strip_1972 : window 1972 240 1624700000 :=
  (window.add (window.add (window.add (window.add piece_1972 (window.add piece_1980 piece_1988))
    (window.add (window.add piece_1996 piece_2004)
    (window.add piece_2012 piece_2020)))
    (window.add (window.add (window.add piece_2028 piece_2036)
    (window.add piece_2044 piece_2052))
    (window.add (window.add piece_2060 piece_2068)
    (window.add piece_2076 piece_2084))))
    (window.add (window.add (window.add piece_2092 (window.add piece_2100 piece_2108))
    (window.add (window.add piece_2116 piece_2124)
    (window.add piece_2132 piece_2140)))
    (window.add (window.add (window.add piece_2148 piece_2156)
    (window.add piece_2164 piece_2172))
    (window.add (window.add piece_2180 piece_2188)
    (window.add piece_2196 piece_2204)))))

end A211384Bit19
#print axioms A211384Bit19.strip_1972
