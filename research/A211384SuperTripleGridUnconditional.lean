import A211384SuperTripleGridFifth

/-!
# A uniform earlier failure with no residual growth or common-factor hypotheses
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

theorem curve_le (h : Third x x y d 1) (hx : 0<x) (hy : 0<y) (hd : 0<d) :
    curve x d ≤ curve x (d*y) := by
  have h₀ := h.log hx hx hy hd (by decide)
  rw [show L 1=0 by simp [L],zero_add] at h₀
  unfold curve row
  simp only [mul_comm,mul_left_comm] at h₀ ⊢
  linarith only [h₀]

/-- Extending the third-difference tests to one arbitrary scale. -/
def Violation (N D : ℕ) : Prop :=
  (∃ x y d, 1<x ∧ 1<y ∧ (Scale x ∨ Scale y) ∧ D≤d ∧ x*x*y*d<N ∧ ¬Third x x y d 1) ∨
  (∃ j, D≤3^j ∧ 3^(j+4)<N ∧ U (j+1)<U j) ∨
    ∃ j, D≤5^j ∧ 5^(j+4)<N ∧ V (j+1)<V j

theorem Violation.mono (h : Violation N D) (hn : N≤m) : Violation m D := by
  rcases h with ⟨x,y,d,hx,hy,hs,hd,ht,he⟩|⟨j,hj,ht,he⟩|⟨j,hj,ht,he⟩
  · exact .inl ⟨x,y,d,hx,hy,hs,hd,ht.trans_le hn,he⟩
  · exact .inr (.inl ⟨j,hj,ht.trans_le hn,he⟩)
  exact .inr (.inr ⟨j,hj,ht.trans_le hn,he⟩)

theorem third_rotate : Third x y z d 1 ↔ Third y z x d 1 := by
  unfold Third
  simp only [mul_comm,mul_left_comm,mul_assoc]

theorem Violation.of_sign (h : SignChange N D) : Violation N D := by
  rcases h with ⟨u,v,w,d,hu,hv,hw,_,hd,ht,he⟩|h
  · left
    by_cases h₁ : u=v
    · subst v;exact ⟨u,w,d,hu.bounds.1,hw.bounds.1,.inl hu,hd,ht,he⟩
    by_cases h₂ : v=w
    · subst w
      exact ⟨v,u,d,hv.bounds.1,hu.bounds.1,.inl hv,hd,
        by rwa [show v*v*u*d = u*v*v*d by ring],fun hh => he (third_rotate.mpr hh)⟩
    have h₃ : w=u := by unfold Scale at hu hv hw;omega
    subst w
    exact ⟨u,v,d,hu.bounds.1,hv.bounds.1,.inl hu,hd,
      by rwa [show u*u*v*d = u*v*u*d by ring],
      fun hh => he (third_rotate.mpr (third_rotate.mpr hh))⟩
  exact .inr (.inl h)

theorem violation_of_rigid (h : Rigid) (D : ℕ) : ∃ N, Violation N D := by
  by_contra! hf
  have h₀ : ∀ x y d, 0<x → 0<y → (Scale x ∨ Scale y) → D≤d → 0<d →
      curve x d ≤ curve x (d*y) := by
    intro x y d hx hy hs hd hd'
    by_cases h₁ : 1<x
    · by_cases h₂ : 1<y
      · exact curve_le (Classical.byContradiction fun he =>
          hf (x*x*y*d+1) (.inl ⟨x,y,d,h₁,h₂,hs,hd,by omega,he⟩)) hx hy hd'
      rw [show y=1 by omega,mul_one]
    simp [show x=1 by omega,curve,row]
  have h₁ : ∀ b s, Scale b → D≤s → 0<s → Good b s := by
    intro b s hb hs hs' n x hn hx
    have hd := hs.trans (Nat.le_mul_of_pos_right _ hn)
    have hd' := Nat.mul_pos hs' hn
    have hb' := hb.factors.pos
    exact ⟨h₀ _ _ _ hb' hx (.inl hb) hd hd',by
      rw [mul_comm b]
      exact h₀ _ _ _ hx hb' (.inr hb) hd hd'⟩
  obtain ⟨s,hs,hs',hc,ht⟩ := h.tail D
  have g₃ := h₁ 3 s (.inl rfl) hs hs'
  have h₃ := ht g₃
  have h₄ : ∀ j, D≤j → V j ≤ V (j+1) := fun j hj => le_of_not_gt fun he =>
    hf (5^(j+4)+1) (.inr (.inr ⟨j,hj.trans (Nat.lt_pow_self (by decide : 1<5)).le,
      by omega,he⟩))
  have h₅ : ∀ j, D≤j → H j ≤ H (j+1) := by
    intro j hj
    unfold H
    rw [pow_succ]
    exact h₀ _ _ _ (by decide) (by decide) (.inl (.inr rfl))
      (hj.trans (Nat.lt_pow_self (by decide : 1<5)).le) (by positivity)
  obtain ⟨j,hj,hp,he⟩ := Fifth_tail h₃ D h₄ h₅
  have g₅ := h₁ 5 (5^j) (.inr rfl) (hj.trans (Nat.lt_pow_self (by decide : 1<5)).le)
    (by positivity)
  have h₆ : Tail 5 (5^j) := build_tail (by decide) (by positivity) g₅
    (fun i => by rw [←pow_add];exact he i)
  exact incompatible h₃ h₆ g₃ g₅ hc hp

theorem unconditional (hD : 0<D) (hg : 0<G) :
    ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ, p≤q → q≤r → p.Prime → q.Prime → r.Prime →
      a (2*(p*q*r)) ≤ G*M (p*q*r) → Violation (2*(p*q*r)) D := by
  rcases five hD hg with h|h
  · obtain ⟨N,hN⟩ := violation_of_rigid h D
    filter_upwards [eventually_ge_atTop N] with p hp₀ q r hpq hqr hp hq hr ha
    exact hN.mono (((hp₀.trans (Nat.le_mul_of_pos_right _ hq.pos)).trans
      (Nat.le_mul_of_pos_right _ hr.pos)).trans (Nat.le_mul_of_pos_left _ (by decide)))
  filter_upwards [h] with p h q r hpq hqr hp hq hr ha
  exact Violation.of_sign (h q r hpq hqr hp hq hr ha)

theorem unconditional_drop (hD : 0<D) :
    ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ, p≤q → q≤r → p.Prime → q.Prime → r.Prime →
      Q 2 (p*q*r)=2 → 2<Q 2 (p*q*r-1) → Violation (2*(p*q*r)) D := by
  filter_upwards [unconditional hD (by decide : 0<4)] with p h q r hpq hqr hp hq hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  exact h q r hpq hqr hp hq hr (two_m (by omega) hv hw)

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.unconditional
#print axioms SuperGrowth.Triple.Uniform.Grid.unconditional_drop
