import A211384SuperTriplePairFixed

/-!
# Uniform growth at every pair of distinct prime deletions
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

theorem every_base (hb : 0<B) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p q r, n=p*q*r → Nat.Prime p → Nat.Prime q → 1<r →
      p<q → a (2*n)*a r ≤ C*(a (p*r)*a (q*r)) →
        Failure (2*n) B := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (large_middle hb C)
  have hu : ∀ᶠ r : ℕ in atTop, ∀ p q : Fin (T+1), (p:ℕ).Prime → (q:ℕ).Prime →
      (p:ℕ)<q → a (2*((p:ℕ)*(q:ℕ)*r))*a r ≤ C*(a ((p:ℕ)*r)*a ((q:ℕ)*r)) →
        Failure (2*((p:ℕ)*(q:ℕ)*r)) B := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun q => ?_
    by_cases hh : (p:ℕ).Prime ∧ (q:ℕ).Prime ∧ (p:ℕ)<q
    · filter_upwards [fixed hh.1 hh.2.1 hh.2.2 hb C] with r h _ _ _
      exact h
    exact Eventually.of_forall fun _ hp hq ho => (hh ⟨hp,hq,ho⟩).elim
  obtain ⟨R,hR⟩ := eventually_atTop.mp hu
  filter_upwards [eventually_gt_atTop (T*T*R)] with n hn p q r hh hp hq hr ho h
  subst n
  by_cases ht : T≤q
  · exact hT q ht p r hp hr h
  have hr₀ : R≤r := by
    by_contra! h'
    exact hn.not_ge (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h'.le)
  exact hR r hr₀ ⟨p,by omega⟩ ⟨q,by omega⟩ hp hq ho h


theorem all_pairs (hb : 0<B) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p q d, n=p*q*d → Nat.Prime p → Nat.Prime q → 1<d →
      p≠q → Q 2 n=2 → ¬Failure (2*n) B → C*common p q d < top p q d := by
  filter_upwards [every_base hb (2*C)] with n h p q d hn hp hq hd hne hv he
  subst n
  by_contra! ht
  have h₀ := smaller hp.pos hq.pos (by omega) hv ht
  apply he
  rcases lt_or_gt_of_ne hne with ho|ho
  · exact h p q d rfl hp hq hd ho h₀
  rw [mul_comm (a (p*d))] at h₀
  exact h q p d (by rw [mul_comm p q]) hq hp hd ho h₀

theorem row_bound (hb : 0<B) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p q d, n=p*q*d → Nat.Prime p → Nat.Prime q → 1<d →
      p≠q → Q 2 n=2 → ¬Failure (2*n) B → C*Q p d < Q p (q*d) := by
  filter_upwards [every_base hb (2*C)] with n h p q d hn hp hq hd hne hv he
  subst n
  by_contra! ht
  have h₀ : a (2*(p*q*d))*a d ≤ 2*C*(a (p*d)*a (q*d)) := by
    rw [←mul_Q 2,hv,mul_assoc p q,←mul_Q p (q*d),←mul_Q p d]
    calc
      _ ≤ 2*(C*Q p d*a (q*d))*a d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht))
      _ = _ := by ring
  apply he
  rcases lt_or_gt_of_ne hne with ho|ho
  · exact h p q d rfl hp hq hd ho h₀
  rw [mul_comm (a (p*d))] at h₀
  exact h q p d (by rw [mul_comm p q]) hq hp hd ho h₀

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.every_base
#print axioms SuperGrowth.Triple.PairWindow.all_pairs
#print axioms SuperGrowth.Triple.PairWindow.row_bound
