import A211384GlobalFamilies137
import A211384GlobalSeal91
import A211384GlobalPure137
import A211384GlobalShape137
import A211384GlobalMixed137
import A211384GlobalDivisors

/-!
# A prime above 137 on one side of any bad step
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

private theorem high_even {e : ℕ} (he : 2∣e) (hl : 5000000≤e)
    (ha : (a e).Coprime 2) : Large 137 e := by
  have h := (even_large he (by omega) ha).1
  obtain ⟨t,ht⟩ := he
  apply large_iff.mpr
  intro hs
  have hs' : Smooth 163 t := fun q hq hd =>
    (hs q hq (hd.trans (by rw [ht];exact dvd_mul_left ..))).trans (by decide)
  have h₀ := supportD163 (by omega : 0<t) (by omega) hs' (by rwa [one_mul,←ht])
  omega

theorem opposite137 {o e : ℕ} (ho : ¬2∣o) (he : 2∣e)
    (ho' : 5000000≤o) (he' : 5000000≤e)
    (ha : (a o).Coprime (a e)) (hi : o+1=e ∨ e+1=o) :
    Large 137 o ∨ Large 137 e := by
  by_cases hg : 2∣a e
  · by_cases hs : Smooth 137 o
    · right
      apply large_iff.mpr
      intro hs'
      have h : (a o).Coprime 6 := by
        rw [show 6=2*3 by decide]
        exact (ha.of_dvd_right hg).mul_right (ha.of_dvd_right (even_three he))
      obtain ⟨p,hp,b,hb,k,hk,hm⟩ := shaped137 ho' ho (down137 ho' ho hs h) h hs' hi
      subst o
      by_cases ht : b=1
      · rw [ht,one_mul] at ho' ha hi
        exact pure137 hp hk ho' hs' ha hi
      exact handles_mixed137 checked91 hp hb ht hk he' he (mixed137 hp hb ht hs' hi) ha hi
    exact .inl (large_iff.mpr hs)
  exact .inr (high_even he he' (Nat.prime_two.coprime_iff_not_dvd.mpr hg).symm)

theorem large_pair137 {n : ℕ} (hu : Bad n) : Large 137 n ∨ Large 137 (n-1) := by
  have h₀ : 5000000<n := lt_of_not_ge fun h => bounded _ h hu
  have h₁ : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
  by_cases h : 2∣n
  · exact (opposite137 (by omega) h (by omega) (by omega) h₁.symm (by omega)).symm
  exact opposite137 h (by omega) (by omega) (by omega) h₁ (by omega)

#print axioms large_pair137
end A211384GreedyTable.Fifth
