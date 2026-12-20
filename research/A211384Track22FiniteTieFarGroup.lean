import A211384Track22FiniteTieFarSmall

/-!
# Compressing two deletions with a factor of nine
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_fifteen_group (hp : 36≤p) (hq : 400≤q) (hi : p<q) (hj : q<r) :
    ∃ j k, 0<j ∧ 0<k ∧ ¬2∣j ∧ p≤9*j ∧ p*r≤k*(9*q) ∧ 3*(j*(9*k))≤p*r := by
  obtain ⟨j,hj',ho,ha,hb⟩ := interp_odd_near (by decide : 0<9) (by omega : 0<p)
  obtain ⟨k,hk,h₁,h₂⟩ := ceil_mul (by omega : 0<9*q) (Nat.mul_pos (by omega : 0<p)
    (by omega : 0<r))
  have h₃ := Nat.mul_le_mul_right r (Nat.le_of_lt hi)
  have h₄ : 6*k≤r := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<q)
    rw [Nat.mul_assoc,Nat.mul_comm r q]
    rw [Nat.mul_left_comm k] at h₂
    have h₅ := Nat.mul_le_mul_left q (by omega : 18≤r)
    rw [Nat.mul_comm q 18] at h₅
    omega
  refine ⟨j,k,hj',hk,ho,by omega,h₁,?_⟩
  have h₅ := Nat.mul_le_mul (by omega : 6*j≤p) h₄
  rw [Nat.mul_left_comm j 9]
  have h₆ : 6*j*(6*k)=36*(j*k) := by rw [show 36=6*6 by decide];ac_rfl
  omega

theorem Prior.tie_fifteen_grouped (h : Prior n)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hy : 0<y)
    (hi : p<q) (hj : q<r) (hc : ThreePrimesOnly p q r y)
    (hd : 9*(q*(r*y))≤u) (he : p*(q*(r*y))≤3*v) (hn : v<n)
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

end A211384Rounding
#print axioms A211384Rounding.tie_fifteen_group
#print axioms A211384Rounding.Prior.tie_fifteen_grouped
