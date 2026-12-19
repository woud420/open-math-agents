import A211384Track22JointFixedMid29

/-!
# Compression across a short pair at twenty-nine
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_route_29 (h : Prior n) (hz : 10000≤z) (ht : 6*(29*z)≤t)
    (hn : 2*t<n) (hi : Q 2 (29*z)≤b) (hj : Q 2 t≤b) :
    Q 8 (2*z)≤b^2*Q 3 ((t+2)/3) := by
  let d := (29*z+4)/5
  have hd : 29*z≤5*d ∧ 5*d≤29*z+4 := by unfold d;omega
  obtain ⟨k,hk,h₁,h₂⟩ := ceil_mul (by omega : 0<3*d) (by omega : 0<t)
  rw [Nat.mul_left_comm k 3] at h₁ h₂
  have ha := h.fo_compress (by omega : 1<2*z) (by decide : 0<8) (by decide : 0<3)
    (.inr (by decide)) (by omega : d≤3*(2*z)) (by omega) hd.1 (by omega) hi
  have hb := h.fo_compress (by omega : 1<d) (by decide : 0<5) hk (.inl (by decide))
    (by omega : (t+2)/3≤k*d) (by omega) (by omega : t≤3*((t+2)/3)) hn hj
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

theorem fixed_plan_29 : FixedPlan 29 17 := by
  apply fixed_plan_of_middle twentyNinePrime (by decide) (by decide) (by decide)
  intro n y z t b h hy hz hu ht hn hc hg hf hi hj _
  let v := if z≤10*y then 10*y else 6*y
  have h₀ : a v*a z≤b^3*a (29*y)*a y :=
    h.fixed_product_29 hy hu (by omega) hc hf hg
  have h₁ : a (29*y)*a (29*y)≤a (8*(2*z))*a v := by
    unfold v
    by_cases he : z≤10*y
    · rw [if_pos he]
      have h₁ := h.product (by decide : 0<3) (by decide : 0<3)
        (by omega : 1<10*y) (.inl (by decide)) (by omega)
      apply Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 29*y≤3*(10*y)))
        (term_mono (by omega : 29*y≤3*(10*y))))
      exact Nat.le_trans h₁ (Nat.mul_le_mul_right _ (term_mono (by omega)))
    rw [if_neg he]
    have h₁ := h.product (by decide : 0<5) (by decide : 0<5)
      (by omega : 1<6*y) (.inl (by decide)) (by omega)
    apply Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 29*y≤5*(6*y)))
      (term_mono (by omega : 29*y≤5*(6*y))))
    exact Nat.le_trans h₁ (Nat.mul_le_mul_right _ (term_mono (by omega)))
  have h₂ := h.fixed_route_29 (by omega) ht (by omega) hi hj
  have h₃ := Nat.mul_le_mul h₂ (Nat.mul_le_mul_right (a z) hf)
  rw [quot,quot] at h₃
  have h₄ := Nat.le_trans h₁ (Nat.mul_le_mul_right _ h₃)
  have h₅ := Nat.mul_le_mul_right (a z) h₄
  rw [Nat.mul_assoc _ (a v)] at h₅
  have h₆ := Nat.le_trans h₅ (Nat.mul_le_mul_left _ h₀)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
  rw [quot]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<29*y))
    (positive (by omega : 0<z)))
  rw [←Nat.mul_assoc (a (29*y)),show 6=(2+1+3:Nat) by decide,Nat.pow_add,Nat.pow_add,Nat.pow_one]
  rw [Nat.pow_succ b 2] at h₆
  exact Nat.le_trans h₆ (Nat.le_of_eq (by ac_rfl))

theorem fixed_step_29 (b c : Nat) : FixedStep 29 b c :=
  fixed_plan_29.step b c

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_route_29
#print axioms A211384Rounding.fixed_plan_29
#print axioms A211384Rounding.fixed_step_29
