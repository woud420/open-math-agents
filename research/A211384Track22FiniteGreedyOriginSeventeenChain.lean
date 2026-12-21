import A211384Track22FiniteGreedyOriginThirteenChain

/-!
# Two short deletions at the repeated prime seventeen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_seventeen_compute {P N X Y B C D E S T : Nat}
    (h₁ : P^2≤E*D) (h₂ : D*P≤S*Y) (h₃ : D*T≤N*B) (h₄ : C*E≤N*Y)
    (h₅ : B≤C) (hd : B*S≤T*Y)
    (hn : N*X<P^2) (hx : Y^3<36*X)  (hb' : 0<B) :
    B^2*Y^5<36^3*P := by
  have h₆ : P*D^2≤N*Y^2 := by
    apply Nat.le_of_mul_le_mul_right _ hb'
    calc
      P*D^2*B = D*(D*P)*B := by ring
      _ ≤ D*(S*Y)*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂)
      _ = D*(B*S)*Y := by ac_rfl
      _ ≤ D*(T*Y)*Y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
      _ = D*T*Y^2 := by ring
      _ ≤ N*B*Y^2 := Nat.mul_le_mul_right _ h₃
      _ = _ := by ring
  have h₇ : P^5*B^2≤N^3*Y^4 := by
    calc
      P^5*B^2 = P*(P^2)^2*B^2 := by ring
      _ ≤ P*(E*D)^2*C^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _))
        (Nat.pow_le_pow_left h₅ _)
      _ = P*D^2*(C*E)^2 := by ring
      _ ≤ N*Y^2*(N*Y)^2 := Nat.mul_le_mul h₆ (Nat.pow_le_pow_left h₄ _)
      _ = _ := by ring
  exact origin_short_charge (k:=2) (j:=4) hn hx (le_of_eq (by ac_rfl))
    (Nat.pow_pos hb') (le_trans (le_of_eq (show P^(2*(2+1))*B^2=P^5*B^2*P by ring))
      (le_trans (Nat.mul_le_mul_right _ h₇) (le_of_eq (by ring)))) (by decide)

theorem Peak.origin_seventeen_chain (h : Peak 17 17 z) (hz : 200≤z)
    (ha : a (z-1)^3<36*a z) :
    a (2*(z-1))^2*a (z-1)^5<36^3*a (17*z) := by
  let w := z-1
  let d := (17*z+4)/5
  let e := (17*z+18)/19
  have hw : z=w+1 := by unfold w;omega
  have hd : 17*z≤5*d ∧ 5*d<17*z+5 := by unfold d;omega
  have he : 17*z≤19*e ∧ 19*e<17*z+19 := by unfold e;omega
  apply origin_seventeen_compute (C:=a (3*w)) (D:=a d) (E:=a (93*w)) (S:=a (69*w))
    (T:=a (138*w)) _ _ _ _ (term_mono (by omega)) _ h.origin_short_loss ha (positive (by omega))
  · rw [Nat.pow_two]
    exact h.before.origin_short_product (by decide : 0<5) (by decide : 0<5)
      (by omega : 1<d) (.inl (by decide)) (by omega) hd.1 hd.1 (by omega) le_rfl
  · exact h.before.origin_short_product (by decide : 0<4) (by decide : 0<19)
      (by omega : 1<e) (.inr (by decide)) (by omega) (by omega) he.1 (by omega) (by omega)
  · exact h.before.origin_short_product (by decide : 0<2) (by decide : 0<69)
      (by omega : 1<2*w) (.inr (by decide)) (by omega) (by omega) (by omega) (by omega) le_rfl
  · exact h.before.origin_short_product (by decide : 0<3) (by decide : 0<93)
      (by omega : 1<w) (.inl (by decide)) (by omega) le_rfl le_rfl (by omega) le_rfl
  exact h.before.origin_short_product (by decide : 0<2) (by decide : 0<69)
    (by omega : 1<w) (.inr (by decide)) (by omega) le_rfl le_rfl (by omega) le_rfl

end A211384Rounding
#print axioms A211384Rounding.origin_seventeen_compute
#print axioms A211384Rounding.Peak.origin_seventeen_chain
