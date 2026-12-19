import A211384Track22JointFixedMediumCube

/-!
# Three tripling quotients followed by two doublings
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_pack_5 (h : Prior n) (ht : 10000≤t) (hn : 82*t<n)
    (hc : Q 2 t≤b) :
    (Q 2 ((t+1)/2)*Q 3 ((t+2)/3))^5*a t^2≤b*a (82*t)^2 := by
  let d := (t+1)/2
  let u := (t+2)/3
  let v := 19*t/10
  have hd : t≤2*d ∧ 2*d≤t+1 := by unfold d;omega
  have hu : t≤3*u ∧ 3*u≤t+2 := by unfold u;omega
  have hv : 10*v≤19*t ∧ 19*t≤10*v+9 := by unfold v;omega
  have ha := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<u)
    (by decide : 0<3) (m:=2) (by change 9*(3*u)<n;omega)
  have hb := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<u)
    (by decide : 0<3) (m:=1) (by change 3*(3*u)<n;omega)
  rw [Nat.pow_one] at hb
  have he := h.product (by decide : 0<2) (by decide : 0<5) (by omega : 1<v)
    (.inr (by decide)) (by omega)
  have h₁ := Nat.le_trans (Nat.mul_le_mul (Nat.le_trans
    (Nat.mul_le_mul_left _ (term_mono hu.1)) hb) (Nat.le_trans
    (Nat.mul_le_mul_left _ (term_mono hu.1)) ha)) (Nat.le_trans
      (Nat.mul_le_mul (term_mono (by change 3*(3*u)≤2*v;omega))
        (term_mono (by change 9*(3*u)≤5*v;omega))) he)
  have h₂ := Nat.mul_le_mul_right (a t) hc
  rw [quot] at h₂
  have h₃ : Q 3 u^3*a t≤b*a (39*d) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
    rw [Nat.pow_succ',Nat.mul_assoc (Q 3 u*_),Nat.mul_mul_mul_comm]
    apply Nat.le_trans h₁
    rw [Nat.mul_comm b,Nat.mul_assoc]
    exact Nat.mul_le_mul (term_mono (by omega)) (Nat.le_trans (term_mono (by omega)) h₂)
  have h₄ := h.repeat_odd (by omega : 1<d) (by decide : 0<39) (by decide) (m:=2)
    (by change 4*(40*d)≤82*t+d;omega) hn
  have h₅ := Nat.le_trans (Nat.mul_le_mul_left (Q 2 d^2) h₃)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_left_comm ..)) (Nat.mul_le_mul_left _ h₄))
  have h₆ := (h.fixed_pack_23 ht hn).1
  rw [←Nat.mul_assoc] at h₅
  rw [Nat.mul_pow,show 5=(2+3:Nat) by decide,Nat.pow_add,Nat.add_comm 2 3,Nat.pow_add,
    Nat.pow_two (a t),Nat.pow_two (a (82*t)),Nat.mul_mul_mul_comm _ _ (Q 3 _ ^3),
    Nat.mul_mul_mul_comm _ _ (a t),←Nat.mul_assoc b]
  exact Nat.mul_le_mul h₅ h₆

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_pack_5
