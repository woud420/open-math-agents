import A211384Track22OffsetLJunctionSlot

/-!
# Order of the two quotients in a narrow gap
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_junction_swap (h : Prior n) (hx : 100≤x) (hn : 2*y<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hl : 7*x+20≤y) (hv : y≤11*x) :
    thirdQ x*halfQ x ≤ b^2*thirdQ y := by
  let u := (x+2)/3
  let e := (x+1)/2
  let d := y/5
  have he : x≤2*e ∧ 2*e≤x+1 := by unfold e;omega
  have hu : x≤3*u ∧ 3*u≤x+2 := by unfold u;omega
  let t := min d (2*x)
  have hd : 5*d≤y ∧ y≤5*d+4 := by unfold d;omega
  have ht : t≤2*x ∧ 2*(7*e)≤5*t ∧ 5*t≤y ∧ (y+2)/3≤2*t := by unfold t;omega
  have h₁ := h.scale threePrime (by omega : 1<u) (by decide : 0<3) (.inl (by decide))
    (by omega)
  have h₂ := h.scale twoPrime (by omega : 1<e) (by decide : 0<7) (.inr (by decide)) (by omega)
  have h₃ := h.scale twoPrime (by omega : 1<t) (by decide : 0<5) (.inr (by decide)) (by omega)
  have h₄ := Nat.mul_le_mul_right (a (3*u)) h₁
  rw [quot] at h₄
  have h₅ := Nat.mul_le_mul h₂ (Nat.le_trans h₄ (term_mono (by omega : 3*(3*u)≤7*e)))
  rw [quot,←Nat.mul_assoc,Nat.mul_comm (Q 2 e)] at h₅
  have h₆ := Nat.mul_le_mul h₃ (Nat.le_trans h₅
    (term_mono (by omega : 2*(7*e)≤5*t)))
  rw [quot,Nat.mul_left_comm] at h₆
  have hh := Nat.mul_le_mul_right (a x) hc
  have hh' := Nat.mul_le_mul_right (a y) hf
  rw [quot] at hh hh'
  have h₇ := Nat.mul_le_mul_left (Q 2 t) (Nat.le_trans (term_mono ht.1)
    (Nat.le_trans hh (Nat.mul_le_mul_left _ (term_mono hu.1))))
  rw [quot,Nat.mul_left_comm] at h₇
  have h₈ := Nat.mul_le_mul_left (Q 3 u*Q 2 e)
    (Nat.le_trans (term_mono ht.2.2.2) h₇)
  rw [Nat.mul_left_comm (Q 3 u*Q 2 e)] at h₈
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<(y+2)/3))
  apply Nat.le_trans h₈
  unfold thirdQ
  rw [Nat.mul_assoc (b^2),quot,Nat.pow_two,Nat.mul_assoc b b]
  exact Nat.mul_le_mul_left _ (Nat.le_trans h₆ (Nat.le_trans
    (term_mono (by omega : 2*(5*t)≤2*y))
    (Nat.le_trans hh' (Nat.mul_le_mul_left _ (term_mono (by omega : y≤3*((y+2)/3)))))))

end A211384Rounding
#print axioms A211384Rounding.Prior.off_junction_swap
