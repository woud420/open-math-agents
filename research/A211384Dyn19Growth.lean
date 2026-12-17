import A211384EdgeInitial
import A211384Dyn19Cert0
import A211384Dyn19Cert1
import A211384Dyn19Cert2
import A211384Dyn19Cert3
import A211384Dyn19Cert4
import A211384Dyn19Cert5
import A211384Dyn19Cert6
import A211384Dyn19Cert7

/-!
# Unconditional growth above six at a ratio of 20/9 through the 127-bit range
-/
namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge
set_option maxHeartbeats 3000000
variable {m n : ℕ}

theorem supply (hl : 2500000≤ m) (hu : m≤2^127) : Supply m := by
  by_cases h : m<11966218241
  · exact supply0 (by omega) h
  by_cases h : m<163428387782657
  · exact supply1 (by omega) h
  by_cases h : m<2169421690260422657
  · exact supply2 (by omega) h
  by_cases h : m<28790528344702238851073
  · exact supply3 (by omega) h
  by_cases h : m<382080259013141164699156481
  · exact supply4 (by omega) h
  by_cases h : m<5070602400911357108715928944641
  · exact supply5 (by omega) h
  by_cases h : m<73537589916824236187436895411634177
  · exact supply6 (by omega) h
  exact supply7 (by omega) (by norm_num at hu;omega)

theorem growth (hl : 155≤ m) (hu : m≤2^127) (hn : 20*m≤9*n) :
    6*a m<a n := by
  rcases le_total m 2500000 with h|h
  · have := initial_forty hl h
    have := increasing (show 2*m<n by omega)
    omega
  exact supply_growth (by omega) (supply h hu) hn

end A211384Dyn19
#print axioms A211384Dyn19.growth
