import A211384Track22ActualFull

/-!
# The two inner offsets force a unit increment when their possible residues are small
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem inner_step (hd : u+d=x) (hu : 0 < u)
    (hs : j*d < u) (ht : j+1 < d) (hj : 0 < j)
    (h₁ : u*x < (u+j)*y) (h₂ : (u+j)*y < u*z) (h₃ : u*z < (u+j)*x)
    (ha : x-1 ∣ (u+j)*y) (hb : b ∣ u*z) (hc : b ∣ x^2-1)
    (hr : (d^2-1)*(j^2-1) < b) : j=1 := by
  obtain ⟨i,k,hz,hy,hi,hij,hk,hkj⟩ := inner_range hd hs h₁ h₂ h₃
  rw [hz,show u=x-d by omega] at hb
  have hg := (Nat.mul_le_mul_left (d^2-1)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_left hij 2) 1)).trans_lt hr
  have hv := conjugate_criterion (by omega : d ≤ x) hc (by omega) hb (by omega) hi hg
  have he : y=x-k := by omega
  rw [he] at ha
  have hw : (d-j-1)*(k-1) < x-1 := by
    have h₀ := Nat.mul_le_mul (show d-j-1 ≤ d by omega) (show k-1 ≤ j by omega)
    rw [Nat.mul_comm d j] at h₀
    omega
  have hl := opposite_criterion (by omega : 1 < x) (by omega : u+j+(d-j)=x)
    (by omega) (by omega) hk hw ha
  rw [show y=x-1 by omega,show z=x+1 by omega] at h₂
  exact both_one hd (by omega) hj h₂

theorem inner_step_simple (hd : u+d=x) (hu : 0 < u) (ht : j+1 < d) (hj : 0 < j)
    (h₁ : u*x < (u+j)*y) (h₂ : (u+j)*y < u*z) (h₃ : u*z < (u+j)*x)
    (ha : x-1 ∣ (u+j)*y) (hb : b ∣ u*z) (hc : b ∣ x^2-1)
    (hr : (d*j)^2 < u) (hl : x ≤ b) : j=1 := by
  have hs : d*j ≤ (d*j)^2 := by rw [sq];exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hj)
  rw [Nat.mul_comm d j] at hs hr
  apply inner_step hd hu (hs.trans_lt hr) ht hj h₁ h₂ h₃ ha hb hc
  rw [Nat.mul_comm j d,mul_pow] at hr
  exact (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)).trans_lt (hr.trans_le (by omega))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.inner_step
#print axioms A211384Rounding.LastFall.inner_step_simple
