import A211384Track22FiniteGreedyOriginSeptDescent

/-!
# The projected values from the two primes below eleven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originElevenL (z : Nat) := a ((11*z+4)/5)
def originElevenR (z : Nat) := a (2*(z-1))
def originElevenT (z : Nat) := a ((11*z+2)/3)

theorem Prior.origin_eleven_floor (h : Prior (11*11*z)) (hz : 50≤z) :
    a (11*z)^3≤a (11*11*z)*originElevenT z^2 := by
  let d := (11*z+2)/3
  have h₁ : 11*z≤3*d := by unfold d;omega
  have h₂ : 27*d<11*11*z := by unfold d;omega
  have h₃ := h.product (by decide : 0<3) (by decide : 0<3)
    (by omega : 1<d) (.inl (by decide)) (by omega)
  have h₄ := h.product (by decide : 0<3) (by decide : 0<9)
    (by omega : 1<d) (.inl (by decide)) (by omega)
  rw [show 9*d=3*(3*d) by omega] at h₄
  change _≤_*a d^2
  apply le_trans (Nat.pow_le_pow_left (term_mono h₁) _)
  rw [Nat.pow_succ,Nat.pow_two,Nat.pow_two]
  apply le_trans (Nat.mul_le_mul_right _ h₃)
  rw [Nat.mul_right_comm, Nat.mul_comm (a (3*(3*d))),←Nat.mul_assoc (a (11*11*z))]
  exact Nat.mul_le_mul_right _ (le_trans h₄ (Nat.mul_le_mul_right _ (term_mono (by omega : 3*(3*(3*d))≤11*11*z))))

theorem Prior.origin_eleven_bound (h : Prior (11*11*z)) (hz : 50≤z) :
    originElevenT z^2*originElevenL z^2≤a (11*11*z)*a (z-1)^3 := by
  let w := z-1
  let d := (11*z+14)/15
  have hw : z=w+1 := by unfold w;omega
  have h₀ : 1<d ∧ d≤w ∧ (11*z+4)/5≤3*d ∧ 3*(3*d)≤7*w := by unfold w d;omega
  have ha : originElevenL z≤a (3*d) := term_mono h₀.2.2.1
  have hb : originElevenT z≤a (4*w) := term_mono (by omega)
  have h₁ := h.product (by decide : 0<3) (by decide : 0<3) h₀.1
    (.inl (by decide)) (by omega)
  have h₂ := h.product (by decide : 0<4) (by decide : 0<7) (by omega : 1<w)
    (.inr (by decide)) (by omega)
  have h₃ := h.product (by decide : 0<4) (by decide : 0<29) (by omega : 1<w)
    (.inr (by decide)) (by omega)
  have h₄ : originElevenL z^2≤a (7*w)*a w := by
    rw [Nat.pow_two]
    exact le_trans (Nat.mul_le_mul ha ha) (le_trans h₁
      (Nat.mul_le_mul (term_mono h₀.2.2.2) (term_mono h₀.2.1)))
  have h₅ : originElevenT z*a (7*w)≤a (29*w)*a w :=
    le_trans (Nat.mul_le_mul_right _ hb) (le_trans h₂
      (Nat.mul_le_mul_right _ (term_mono (by omega))))
  have h₆ : originElevenT z*a (29*w)≤a (11*11*z)*a w :=
    le_trans (Nat.mul_le_mul_right _ hb) (le_trans h₃
      (Nat.mul_le_mul_right _ (term_mono (by omega))))
  calc
    _ ≤ originElevenT z^2*(a (7*w)*a w) := Nat.mul_le_mul_left _ h₄
    _ = originElevenT z*(originElevenT z*a (7*w))*a w := by ring
    _ ≤ originElevenT z*(a (29*w)*a w)*a w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₅)
    _ = originElevenT z*a (29*w)*a w^2 := by ring
    _ ≤ a (11*11*z)*a w*a w^2 := Nat.mul_le_mul_right _ h₆
    _ = _ := by unfold w;ring

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_eleven_floor
#print axioms A211384Rounding.Prior.origin_eleven_bound
