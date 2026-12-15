import A211384GlobalDivisors

/-!
# Large primes on both sides when three divides the odd index
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

private theorem constrained_odd {b s o e u : ℕ} (hu : u<5000000)
    (hs : s∣o) (ho : ¬2∣o) (he : 2∣e)
    (ho' : 5000000≤o) (ha : (a o).Coprime (a e))
    (hf : ∀ {t : ℕ}, 0<t → ¬2∣t → Smooth b t →
      (a (1*(s*t))).Coprime 3 → s*t≤u) : Large b o := by
  apply large_iff.mpr
  intro hm
  obtain ⟨t,ht⟩ := hs
  have ht' : t∣o := by rw [ht];exact dvd_mul_left ..
  have ht'' : 0<t := Nat.pos_of_mul_pos_left (by omega : 0<s*t)
  have h₀ := hf ht'' (fun h => ho (h.trans ht')) (hm.of_dvd ht')
    (by rw [one_mul,←ht];exact ha.of_dvd_right (even_three he))
  omega

theorem both_large {o e : ℕ} (ho : ¬2∣o) (he : 2∣e)
    (ho' : 5000000≤o) (he' : 5000000≤e) (ha : (a o).Coprime (a e)) (hd : 3∣o) :
    Large 97 o ∧ Large 163 e ∧ (15∣o → Large 151 o) ∧ (45∣o → Large 349 o) := by
  refine ⟨constrained_odd (by decide : 2341323<5000000) hd ho he ho' ha supportD97,?_,
    fun h => constrained_odd (by decide : 365835<5000000) h ho he ho' ha supportD151,
    fun h => constrained_odd (by decide : 308025<5000000) h ho he ho' ha supportD349⟩
  have h₀ : (a e).Coprime 2 := ha.symm.of_dvd_right ((show 2∣a 3 by decide).trans (term_dvd hd))
  have h₁ := (even_large he (by omega) h₀).1
  obtain ⟨t,ht⟩ := he
  exact large_iff.mpr (fun hm => by
    have h := supportD163 (by omega : 0<t) (by omega)
      (hm.of_dvd (by rw [ht];exact dvd_mul_left ..)) (by rwa [one_mul,←ht])
    omega)

theorem bad_both_large {n : ℕ} (hu : Bad n) :
    (n%6=3 → Large 97 n ∧ Large 163 (n-1)) ∧
    (n%6=4 → Large 163 n ∧ Large 97 (n-1)) := by
  have h₀ : 5000000<n := lt_of_not_ge fun h => bounded _ h hu
  have h₁ : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
  constructor
  · intro h
    obtain ⟨hs,ht,_⟩ := both_large (by omega) (by omega) (by omega) (by omega) h₁ (by omega)
    exact ⟨hs,ht⟩
  intro h
  obtain ⟨hs,ht,_⟩ := both_large (by omega) (by omega) (by omega) (by omega) h₁.symm (by omega)
  exact ⟨ht,hs⟩

#print axioms both_large
#print axioms bad_both_large
end A211384GreedyTable.Fifth
