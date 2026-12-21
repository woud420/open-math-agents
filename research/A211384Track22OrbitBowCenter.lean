import A211384Track22OrbitBowAdjacent

/-!
# Reducing the quotient difference modulo the part of the predecessor outside a comparison term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_center {X P L U : Nat} (hy : X < P)
    (hs : L*X=U*P+1) (hu : b ∣ U) (hk : k ≤ L-U) (hb : b ∣ k) :
    0 < L-U-k ∨ b=1 := by
  by_cases hh : L-U=k
  · have ht := Nat.lt_of_mul_lt_mul_right
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left U (Nat.le_of_lt hy)) (by omega : U*P < L*X))
    have hl : b ∣ L := by
      rw [show L=k+U by omega]
      exact Nat.dvd_add hb hu
    have hw := Nat.dvd_sub (Nat.dvd_mul_right_of_dvd hl X) (Nat.dvd_mul_right_of_dvd hu P)
    rw [hs,Nat.add_sub_cancel_left] at hw
    exact .inr (Nat.eq_one_of_dvd_one hw)
  exact .inl (by omega)

theorem orbit_bow_lower {X Y P L U : Nat} (hx : Y < X)
    (hs : L*X=U*P+1) (he : b ∣ Y) (hu : b ∣ U) (hb : b ∣ k)
    (hl : k < L-U) (hm : (L-U-k)*(X-Y) ≤ b) :
    X=Y+1 ∧ L-U=k+1 := by
  let r := L-U-k
  have hr : 0 < r := by unfold r;omega
  have ht : L=U+k+r := by unfold r;omega
  have h₀ := Nat.dvd_mul_right_of_dvd (Nat.dvd_add hu hb) X
  have h₁ := Nat.dvd_mul_right_of_dvd hu P
  have h₂ := Nat.dvd_mul_left_of_dvd he r
  rw [ht,Nat.add_mul] at hs
  have h₃ : r*(X-Y)=1 := by
    have hw := Nat.dvd_sub h₁ (Nat.dvd_add h₀ h₂)
    have hf := Nat.mul_pos hr (Nat.sub_pos_of_lt hx)
    change r*(X-Y) ≤ b at hm
    rw [Nat.mul_sub] at hf hm ⊢
    by_cases hh : 0 < U*P-((U+k)*X+r*Y)
    · have := Nat.le_of_dvd hh hw
      omega
    omega
  have h₄ := Nat.le_mul_of_pos_left (X-Y) hr
  have h₅ := Nat.le_mul_of_pos_right r (Nat.sub_pos_of_lt hx)
  unfold r at *
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_center
#print axioms A211384Rounding.orbit_bow_lower
