import A211384WidePrimeSplit

/-!
# A gap in the size of prime terms at a crossing

Write a((q−1)t)=xu and a(qt)=(x+1)v, where x=a(q−1).
If v≥u then v≤W. Otherwise v≥x+1 and (x+1)²<A.
For W²<A the case v>u is impossible. With sufficiently large
simple-prime mass, these alternatives force a large contribution
at q itself or at its strict multiples qj.
-/

namespace A211384Wide
open A211384ABC Filter Finset A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2200000

variable {p q t x u v A W H T : ℕ}

theorem crossing_gap (hv : 0<v) (h₀ : x*u<(x+1)*v) (h₁ : (x+1)*v<A)
    (h₂ : A≤x*u+W) (h₃ : W^2≤A) :
    u=v ∧ v<W ∨ v<u ∧ x+1≤v := by
  rcases lt_trichotomy u v with h|h|h
  · have h₄ := Nat.mul_le_mul_left x (show u+1≤v from h)
    rw [Nat.mul_succ] at h₄
    rw [Nat.succ_mul] at h₁
    have h₅ : x+1≤W := by omega
    have h₆ : u<W := by omega
    have h₈ : x*u+W<W^2 := by
      have h₉ := Nat.mul_le_mul (show x≤W-1 by omega) (show u≤W-1 by omega)
      have h₁₀ : 1<W := by omega
      have h₁₁ : W-1+1=W := by omega
      nlinarith
    omega
  · subst u
    rw [Nat.succ_mul] at h₁
    exact Or.inl ⟨rfl,by omega⟩
  have h₄ := Nat.mul_le_mul_left x (show v+1≤u from h)
  rw [Nat.mul_succ] at h₄
  rw [Nat.succ_mul] at h₀
  exact Or.inr ⟨h,by omega⟩

theorem crossing_charge (hv : 0<v) (h₀ : x*u<(x+1)*v)
    (h₁ : (x+1)*v<A) (h₂ : A≤x*u+W) (h₃ : W^4≤A)
    (hH : H≤x+1) (hT : T≤v) (h₄ : A^3<(H*T)^4) :
    u=v ∧ v<W ∧ A≤(x+1)*W ∧ A<H^2 ∨
    v<u ∧ x+1≤v ∧ (x+1)^2<A ∧ A<T^4 := by
  have h₅ : W^2≤A := by
    apply le_trans _ h₃
    rw [show 4=2*2 by decide,pow_mul]
    exact Nat.le_self_pow (by decide) _
  rw [mul_pow] at h₄
  rcases crossing_gap hv h₀ h₁ h₂ h₅ with ⟨rfl,h⟩|⟨h,h'⟩
  · refine .inl ⟨rfl,h,?_,?_⟩
    · rw [add_mul,one_mul]
      exact h₂.trans (Nat.add_le_add_right (Nat.mul_le_mul_left x h.le) _)
    by_contra! h'
    apply h₄.not_ge
    rw [show 4=2*2 by decide,pow_mul H]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left h' _)
      ((Nat.pow_le_pow_left (hT.trans h.le) _).trans h₃)).trans_eq (by ring)
  have h₆ : (x+1)^2<A := by
    rw [sq]
    exact (Nat.mul_le_mul_left _ h').trans_lt h₁
  refine .inr ⟨h,h',h₆,?_⟩
  by_contra! h'
  apply h₄.not_ge
  rw [show 4=2*2 by decide,pow_mul H]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left
    ((Nat.pow_le_pow_left hH 2).trans h₆.le) _) h').trans_eq (by ring)

#print axioms crossing_gap
#print axioms crossing_charge
end A211384Wide
