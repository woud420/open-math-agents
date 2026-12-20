import A211384Track22FiniteTieWeightedPair

/-!
# Rounding down the terminal interval of the comparison
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_weight_grouped (h : Prior n)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hy : 0<y)
    (hi : p<q) (hj : q<r) (hc : ThreePrimesOnly p q r y)
    (hd : 9*(q*(r*y))≤u) (he : p*(q*(r*y))≤3*v+2) (hn : v<n)
    (hl : 36≤p) (hm : 400≤q) (hu : u<n) :
    modulus (p*(q*(r*y)))*a (r*y)≤a u*a v := by
  have ht := Nat.lt_of_lt_of_le hq.large (Nat.le_mul_of_pos_right _ hy)
  obtain ⟨j,k,hj',hk,hj₁,ha,hb,hw⟩ := tie_fifteen_group hl hm hi hj
  have h₁ := Nat.mul_le_mul_right (q*y) ha
  rw [Nat.mul_comm 9 j,Nat.mul_assoc] at h₁
  have h₂ := Nat.mul_le_mul_right y hb
  rw [Nat.mul_assoc,Nat.mul_assoc k,Nat.mul_assoc 9] at h₂
  have h₃ := Nat.mul_le_mul_right (q*y) hw
  rw [Nat.mul_assoc,Nat.mul_assoc j,Nat.mul_assoc 9,Nat.mul_left_comm 9 k,
    Nat.mul_assoc p,Nat.mul_left_comm r q] at h₃
  have h₄ := h.product hj' hk (by omega : 1<9*(q*y)) (.inl hj₁) (by omega)
  have h₅ := Nat.le_trans (Nat.mul_le_mul (term_mono h₁) (term_mono h₂))
    (Nat.le_trans h₄ (Nat.mul_le_mul_right _
      (term_mono (by omega : j*(k*(9*(q*y)))≤v))))
  have h₆ := h.product (by decide : 0<9) (by omega : 0<r) ht (.inl (by decide))
    (by rw [Nat.mul_left_comm r q];omega)
  rw [Nat.mul_left_comm r q] at h₆
  have h₇ := Nat.le_trans h₆ (Nat.mul_le_mul_right _ (term_mono hd))
  have h₈ := small_mod_three hp hq hr hy hc
  rw [Nat.mul_assoc (a (q*(r*y)))] at h₈
  have h₉ := Nat.le_trans h₈ (Nat.mul_le_mul_left _ h₅)
  rw [Nat.mul_left_comm _ (a v),Nat.mul_comm (a (q*(r*y)))] at h₉
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q*y))
  rw [Nat.mul_right_comm (modulus _)]
  exact Nat.le_trans h₉ (Nat.le_trans (Nat.mul_le_mul_left _ h₇) (Nat.le_of_eq (by ac_rfl)))

theorem Prior.tie_weight_wide (h : Prior n)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hy : 0<y)
    (hi : p<q) (hj : q<r) (hc : ThreePrimesOnly p q r y)
    (hd : p*(q*(r*y))≤2*u) (he : p*(q*(r*y))≤3*v+2) (hn : v<n)
    (hm : 400≤q) (hu : u<n) :
    modulus (p*(q*(r*y)))*a (r*y)≤a u*a v := by
  by_cases hl : 36≤p
  · have hv := Nat.mul_le_mul_right (q*(r*y)) hl
    exact h.tie_weight_grouped hp hq hr hy hi hj hc (by omega) he hn hl hm hu
  have hp' := hp.large
  obtain ⟨k,hk,ho,ha,hb⟩ := interp_odd_near (by omega : 0<q)
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<r))
  have h₁ := Nat.mul_le_mul_right r (by omega : p≤35)
  have h₂ := Nat.mul_le_mul_right r hm
  have h₃ : 3*k≤r := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<q)
    rw [Nat.mul_assoc,Nat.mul_comm r q]
    omega
  have h₄ := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (q*y) h₃)
  rw [Nat.mul_assoc,Nat.mul_left_comm p 3,Nat.mul_left_comm r q] at h₄
  have h₅ := Nat.mul_le_mul_right (q*(r*y)) hp'
  exact h.small_mod_fit hp hq hr hy hc hk (.inr ho) ha (by omega) (by omega) hn

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_weight_grouped
#print axioms A211384Rounding.Prior.tie_weight_wide
