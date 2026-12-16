import A211384SuperTripleGridSquared

/-!
# Uniform reduction to prime scales with the repeated scale fixed
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k D : ℕ}


variable {w X Y Z i j : ℕ}


variable {b c s : ℕ}


variable {a' : ℝ}

variable {α β X' Y' : ℝ}

theorem prime_scale (h : Scale b) : b.Prime := by rcases h with rfl|rfl <;> decide

/-- Among the mixed third differences, only repeated scales 3 and 5 need be used. -/
def PrimeLoss (N D : ℕ) : Prop :=
  (∃ x y d, Scale x ∧ y.Prime ∧ D≤d ∧ x*x*y*d<N ∧ ¬Third x x y d 1) ∨
  (∃ j, D≤3^j ∧ 3^(j+4)<N ∧ U (j+1)<U j) ∨
    ∃ j, D≤5^j ∧ 5^(j+4)<N ∧ V (j+1)<V j

theorem PrimeLoss.of_sign (h : SignChange N D) : PrimeLoss N D := by
  rcases h with ⟨u,v,w,d,hu,hv,hw,_,hd,ht,he⟩|h
  · left
    by_cases h₁ : u=v
    · subst v;exact ⟨u,w,d,hu,prime_scale hw,hd,ht,he⟩
    by_cases h₂ : v=w
    · subst w
      exact ⟨v,u,d,hv,prime_scale hu,hd,
        by rwa [show v*v*u*d = u*v*v*d by ring],fun hh => he (third_rotate.mpr hh)⟩
    have h₃ : w=u := by unfold Scale at hu hv hw;omega
    subst w
    exact ⟨u,v,d,hu,prime_scale hv,hd,
      by rwa [show u*u*v*d = u*v*u*d by ring],
      fun hh => he (third_rotate.mpr (third_rotate.mpr hh))⟩
  exact .inr (.inl h)

theorem PrimeLoss.mono (h : PrimeLoss N D) (hn : N≤m) : PrimeLoss m D := by
  rcases h with ⟨x,y,d,hx,hy,hd,ht,he⟩|⟨j,hj,ht,he⟩|⟨j,hj,ht,he⟩
  · exact .inl ⟨x,y,d,hx,hy,hd,ht.trans_le hn,he⟩
  · exact .inr (.inl ⟨j,hj,ht.trans_le hn,he⟩)
  exact .inr (.inr ⟨j,hj,ht.trans_le hn,he⟩)

theorem prime_of_rigid (h : Rigid) (D : ℕ) : ∃ N, PrimeLoss N D := by
  by_contra! hf
  have h₀ : ∀ b, Scale b → Axis b D := by
    intro b hb
    apply Axis.of_primes _ hb.factors.pos
    intro d x hd hd' hx
    exact Classical.byContradiction fun he =>
      hf (b*b*x*d+1) (.inl ⟨b,x,d,hb,hx,hd,by omega,he⟩)
  have h₁ : ∀ j, D≤5^j → V j ≤ V (j+1) := fun j hj => le_of_not_gt fun he =>
    hf (5^(j+4)+1) (.inr (.inr ⟨j,hj,by omega,he⟩))
  exact cannot_be_rigid (h₀ 3 (.inl rfl)) (h₀ 5 (.inr rfl)) h₁ h

theorem prime (hD : 0<D) (hg : 0<G) :
    ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ, p≤q → q≤r → p.Prime → q.Prime → r.Prime →
      a (2*(p*q*r)) ≤ G*M (p*q*r) → PrimeLoss (2*(p*q*r)) D := by
  rcases five hD hg with h|h
  · obtain ⟨N,hN⟩ := prime_of_rigid h D
    filter_upwards [eventually_ge_atTop N] with p hp₀ q r hpq hqr hp hq hr ha
    exact hN.mono (((hp₀.trans (Nat.le_mul_of_pos_right _ hq.pos)).trans
      (Nat.le_mul_of_pos_right _ hr.pos)).trans (Nat.le_mul_of_pos_left _ (by decide)))
  filter_upwards [h] with p h q r hpq hqr hp hq hr ha
  exact PrimeLoss.of_sign (h q r hpq hqr hp hq hr ha)

theorem prime_drop (hD : 0<D) :
    ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ, p≤q → q≤r → p.Prime → q.Prime → r.Prime →
      Q 2 (p*q*r)=2 → 2<Q 2 (p*q*r-1) → PrimeLoss (2*(p*q*r)) D := by
  filter_upwards [prime hD (by decide : 0<4)] with p h q r hpq hqr hp hq hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  exact h q r hpq hqr hp hq hr (two_m (by omega) hv hw)

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.prime
#print axioms SuperGrowth.Triple.Uniform.Grid.prime_drop
