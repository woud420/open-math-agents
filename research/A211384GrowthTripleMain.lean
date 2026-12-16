import A211384GrowthTripleFive

/-!
# The two-prime cofactor must provide a large independent contribution
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}


theorem large_cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ho : p<q) (hr₀ : 500≤r) (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) :
    128*(common p q r)^2 < (cost p q r)^2 := by
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr₀
  have h : Bound (2*(p*q*r)) p q r (common p q r) (2*cost p q r) :=
    charge hp hq hr he (by omega) hv
  have hg := common_pos hp.pos q hr.pos
  have h₀ : 512*(common p q r)^2 < (2*cost p q r)^2 := by
    by_cases h₂ : p=2
    · subst p
      by_cases h₅ : q=5
      · subst q
        have hl := low_double (by omega) hv
        have hs := cost_le (by decide : 0<2) (by decide : 0<5) r
        rw [show expense 2 5=1 by decide +kernel] at hs
        apply False.elim (five (by omega) he ?_)
        unfold Bound at h ⊢
        exact (Nat.mul_le_mul_right _ hg).trans (h.trans
          (Nat.mul_le_mul_right _ (by omega)))
      exact even hq ho h₅ hr₀ hg he h
    exact odd hp hq (by have := hp.two_le;omega) ho hr₀ hg he h
  rw [mul_pow] at h₀
  omega

theorem earlier_decrease (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ho : p<q) (hr₀ : 500≤r) (hv : mult 2 (p*q*r)=2)
    (hc : (cost p q r)^2 ≤ 128*(common p q r)^2) : Decrease (2*(p*q*r)) :=
  Classical.byContradiction fun he => hc.not_gt (large_cost hp hq hr ho hr₀ hv he)

theorem small_cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ho : p<q) (hr₀ : 500≤r) (hv : mult 2 (p*q*r)=2)
    (hc : expense p q ≤ 11) : Decrease (2*(p*q*r)) := by
  apply earlier_decrease hp hq hr ho hr₀ hv
  have h₁ := Nat.pow_le_pow_left ((cost_le hp.pos hq.pos r).trans hc) 2
  have h₂ := pow_pos (common_pos hp.pos q hr.pos) 2
  omega

theorem family (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ho : p<q) (hv : mult 2 (p*q*r)=2)
    (hf : (p=2 ∧ q≤23) ∨ (p=3 ∧ q≤23) ∨ (p=5 ∧ q=7)) :
    Decrease (2*(p*q*r)) := by
  have hp' : p≤5 := by omega
  have hq' : q≤23 := by omega
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  have h₁ := low_double (by omega) hv
  have hr' : 500≤r := by
    by_contra! hu
    have := Nat.mul_le_mul (Nat.mul_le_mul hp' hq') hu.le
    omega
  apply small_cost hp hq hr ho hr' hv
  have h₂ : q=3 ∨ q=5 ∨ q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19 ∨ q=23 := by
    have := hp.two_le
    interval_cases q <;> first | omega | (exfalso; revert hq;decide)
  rcases hf with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,rfl⟩
  · rcases h₂ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rcases h₂ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  decide +kernel

end A211384GrowthTriple
#print axioms A211384GrowthTriple.large_cost
#print axioms A211384GrowthTriple.earlier_decrease
#print axioms A211384GrowthTriple.small_cost
#print axioms A211384GrowthTriple.family
