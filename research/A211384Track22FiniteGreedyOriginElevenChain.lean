import A211384Track22FiniteGreedyOriginElevenUpper

/-!
# Charging one projected deletion above the fivefold scale and one below it
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_eleven_last (h : Prior (11*11*z)) (hz : 50≤z) :
    a (11*z)^2*originElevenR z≤a (11*11*z)*a (z-1)*originElevenL z := by
  let w := z-1
  let d := (11*z+4)/5
  have hw : z=w+1 := by unfold w;omega
  have h₀ : 11*z≤5*d ∧ 5*(5*d)≤57*w := by unfold w d;omega
  have ha := term_mono h₀.1
  have h₁ := h.product (by decide : 0<5) (by decide : 0<5) (by omega : 1<d)
    (.inl (by decide)) (by omega)
  have h₂ := h.product (by decide : 0<2) (by decide : 0<57) (by omega : 1<w)
    (.inr (by decide)) (by omega)
  rw [Nat.pow_two]
  apply le_trans (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul ha ha)
    (le_trans h₁ (Nat.mul_le_mul_right _ (term_mono h₀.2)))))
  rw [Nat.mul_right_comm,Nat.mul_comm (a (57*w))]
  exact Nat.mul_le_mul_right _ (le_trans h₂
    (Nat.mul_le_mul_right _ (term_mono (by omega : 2*(57*w)≤11*11*z))))

theorem origin_eleven_compute {P N X Y S U V : Nat} (hu : 0<U)
    (h₁ : P^3≤N*S^2) (h₂ : S^2*U^2≤N*Y^3) (h₃ : P^2*V≤N*Y*U)
    (h₄ : N*X<P^2) (hx : Y^3<36*X) (hy : 0<Y) :
    U*V*Y^5<36^3*P := by
  have hh : P^3*U^2≤N^2*Y^3 := by
    apply le_trans (Nat.mul_le_mul_right _ h₁)
    rw [Nat.mul_assoc,Nat.pow_two N,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h₂
  have he : P^5*(U*V)≤N^3*Y^4 := by
    apply Nat.le_of_mul_le_mul_right _ hu
    apply le_trans (le_of_eq (show P^5*(U*V)*U=P^3*U^2*(P^2*V) by ring))
    exact le_trans (Nat.mul_le_mul hh h₃) (le_of_eq (by ring))
  apply Nat.lt_of_mul_lt_mul_left (a:=P^5)
  apply Nat.lt_of_mul_lt_mul_right (a:=Y^4)
  calc
    P^5*(U*V*Y^5)*Y^4 = P^5*(U*V)*(Y^3)^3 := by ring
    _ ≤ P^5*(U*V)*(36*X)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx.le _)
    _ ≤ N^3*Y^4*(36*X)^3 := Nat.mul_le_mul_right _ he
    _ = (N*X)^3*36^3*Y^4 := by ring
    _ < (P^2)^3*36^3*Y^4 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left h₄ (by decide)) (by decide)) (Nat.pow_pos hy)
    _ = _ := by ring

theorem Peak.origin_eleven_chain (h : Peak 11 11 z) (hz : 50≤z) (ha : a (z-1)^3<36*a z) :
    originElevenL z*originElevenR z*a (z-1)^5<36^3*a (11*z) := by
  have hx := Nat.mul_lt_mul_of_pos_right ((value_top (by decide) (by omega)).mp h.loss)
    (positive (by omega : 0<z))
  unfold value at hx
  rw [Nat.mul_right_comm (Q 11 z),quot,←Nat.pow_two (a (11*z))] at hx
  exact origin_eleven_compute (by exact positive (by omega : 0<(11*z+4)/5))
    (h.before.origin_eleven_floor hz) (h.before.origin_eleven_bound hz)
    (h.before.origin_eleven_last hz) hx ha (positive (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_eleven_last
#print axioms A211384Rounding.origin_eleven_compute
#print axioms A211384Rounding.Peak.origin_eleven_chain
