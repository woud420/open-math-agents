import A211384Track22FiniteSquareFifteen

/-!
# Five steps suffice to control growth, including the first boundary

The smaller index x and the boundary y need only satisfy x+5≤y≤2x.
Bounds at x and y transfer to the first multiples of three and five
after x. Both precede y, so Prior (2*y) suffices. No factorization
assumptions on x or y are needed.
-/
namespace A211384Rounding

variable {n x y b c e q z w p k d : Nat}

theorem Prior.two_last (h : Prior n) (hx : 81≤x) (hl : x+5≤y)
    (hu : y≤2*x) (hn : 2*y≤n) (hb : Q 2 x≤b) (hc : Q 2 y≤c) :
    a (2*y)<(c*b)^(13*Nat.log 2 x+2) := by
  let d := (x+4)/5
  let D := (x+2)/3
  have h₁ : x≤5*d ∧ 5*d≤x+4 := by unfold d;omega
  have h₂ : x≤3*D ∧ 3*D≤x+2 := by unfold D;omega
  have h₃ := low_middle (by omega) hu h₁.1 (by omega) hb hc
  have h₄ := low_middle (by omega) hu h₂.1 (by omega) hb hc
  have h₅ := h.row (by decide : 0<2) (by decide : 0<5) (by omega : 1<d)
    (.inr (by decide)) (by omega)
  have h₆ := h.row (by decide : 0<2) (by decide : 0<3) (by omega : 1<D)
    (.inr (by decide)) (by omega)
  have hk : 2≤c*b := by
    have := quotient_spacing (by omega : 0<d) (by decide : 0<1) (by decide : 1≤2)
    have := q_pos (by decide : 0<1) (by omega : 0<d)
    omega
  have h₇ := h.two_near (by omega : 9≤d)
    (.inr ⟨by omega,(by omega : 5*d≤3*D+4)⟩) (by omega)
    (by omega) hk (Nat.le_trans h₅ h₃) (Nat.le_trans h₆ h₄)
    (by omega : 10≤x) (by omega)
  have h₈ := low_chain (by omega) hu (Nat.le_refl (2*y)) hb hc
  rw [←Nat.mul_assoc] at h₈
  have h₉ := Nat.lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1<2) x)
    (Nat.pow_le_pow_left hk _)
  have h₁₀ := Nat.lt_of_le_of_lt h₇ (Nat.mul_lt_mul_of_pos_right h₉
    (Nat.pow_pos (by omega : 0<c*b)))
  have h₁₁ := Nat.lt_of_le_of_lt h₈ (Nat.mul_lt_mul_of_pos_left h₁₀ (by omega : 0<c*b))
  rw [←Nat.pow_add,←Nat.pow_succ',show ((Nat.log 2 x).succ+12*Nat.log 2 x).succ=
    13*Nat.log 2 x+2 by omega] at h₁₁
  exact h₁₁

theorem Prior.last_five (h : Prior n) (hy : 162≤y) (hn : 2*y≤n)
    (hb : 0<b) (hc : Q 2 y≤c) (ha : (c*b)^(13*Nat.log 2 y+2)≤a (2*y)) :
    (∀ x, x+5≤y → y≤2*x → b<Q 2 x) ∧ b*a (y-5)<c*a y := by
  have h₁ : ∀ x, x+5≤y → y≤2*x → b<Q 2 x := by
    intro x hl hu
    apply Nat.lt_of_not_ge
    intro hh
    have := q_pos (by decide : 0<2) (by omega : 0<y)
    have h₂ := Nat.pow_le_pow_right (Nat.mul_pos (by omega : 0<c) hb)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 13
        (Nat.log_mono_right (b:=2) (by omega : x≤y))) 2)
    exact Nat.not_lt_of_ge (Nat.le_trans h₂ ha) (h.two_last (by omega) hl hu hn hh hc)
  have h₂ := Nat.mul_lt_mul_of_pos_right (h₁ (y-5) (by omega) (by omega))
    (positive (by omega : 0<y-5))
  have h₃ := Nat.mul_le_mul_right (a y) hc
  rw [quot] at h₂ h₃
  exact ⟨h₁,Nat.lt_of_lt_of_le h₂ (Nat.le_trans (term_mono (by omega)) h₃)⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.two_last
#print axioms A211384Rounding.Prior.last_five
