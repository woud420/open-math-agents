import A211384GlobalOrbitUse
import A211384GlobalShape137
import A211384GlobalRows7x127
import A211384GlobalRows17x127
import A211384GlobalRows67x127
import A211384GlobalRows97x127
import A211384GlobalRows103x127
import A211384GlobalRows721x127
import A211384GlobalRows1751x127
import A211384GlobalRows17x73
import A211384GlobalRows41x73
import A211384GlobalRows113x109
import A211384GlobalRows101x59

/-!
# Mixed families in the odd support when both indices are 131-smooth
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxHeartbeats 3000000

private theorem handles127 {e k c : ℕ} (hc : Small131 base91 cuts91 tails91 91)
    (hb : c∈[7,17,67,97,103,721,1751]) (hk : 3≤k)
    (he : 5000000≤e) (hh : 2∣e) (hs : Smooth 131 e)
    (ha : (a (c*127^k)).Coprime (a e)) (hi : c*127^k+1=e ∨ e+1=c*127^k) : False := by
  have h₀ : 91∣a (127^3) := by
    rw [←table_eq _ (by decide) (by decide)]
    decide +kernel
  have h₁ : 91∣a (c*127^k) := h₀.trans (term_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ hk) c))
  have h₂ := ha.symm.of_dvd_right h₁
  simp at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit_exclude hc cover7x127 check7x127 hk he hh hs h₂ hi
  · exact orbit_exclude hc cover17x127 check17x127 hk he hh hs h₂ hi
  · exact orbit_exclude hc cover67x127 check67x127 hk he hh hs h₂ hi
  · exact orbit_exclude hc cover97x127 check97x127 hk he hh hs h₂ hi
  · exact orbit_exclude hc cover103x127 check103x127 hk he hh hs h₂ hi
  · exact orbit_exclude hc cover721x127 check721x127 hk he hh hs h₂ hi
  exact orbit_exclude hc cover1751x127 check1751x127 hk he hh hs h₂ hi

theorem handles_mixed137 {e k c p : ℕ} (hc : Small131 base91 cuts91 tails91 91)
    (hp : p∈[59,73,109,127]) (hb : c∈cof131 p) (hne : c≠1) (hk : 3≤k)
    (he : 5000000≤e) (hh : 2∣e) (hs : Smooth 131 e)
    (ha : (a (c*p^k)).Coprime (a e)) (hi : c*p^k+1=e ∨ e+1=c*p^k) : False := by
  simp at hp
  rcases hp with rfl|rfl|rfl|rfl
  · simp [cof131,hne] at hb
    subst c
    exact orbit_witness checked1547 cover101x59 check101x59 hk he hh hs ha hi (by decide +kernel)
  · simp [cof131,hne] at hb
    rcases hb with rfl|rfl
    · exact orbit_witness checked35 cover17x73 check17x73 hk he hh hs ha hi (by decide +kernel)
    exact orbit_witness checked35 cover41x73 check41x73 hk he hh hs ha hi (by decide +kernel)
  · simp [cof131,hne] at hb
    subst c
    exact orbit_witness checked35 cover113x109 check113x109 hk he hh hs ha hi (by decide +kernel)
  exact handles127 hc (by simpa [cof131,hne] using hb) hk he hh hs ha hi

#print axioms handles_mixed137
end A211384GreedyTable.Fifth
