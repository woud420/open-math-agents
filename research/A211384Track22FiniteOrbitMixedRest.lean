import A211384Track22FiniteOrbitMixedMiddle
import A211384Track22FiniteOrbitLocalRest

/-!
# Greedy multiplier budget for all proper deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_mixed_after (h : Peak p q z) (hi : 0< i)
    (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (hx : x∣z) (hl : x<z) :
    a z^i*Nat.gcd (a (q*x)) (a z)≤a (z-1)^i*faceTrim q z x*a z := by
  have hz' := Nat.zero_lt_of_lt h.base
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hx' := Nat.pos_of_dvd_of_pos hx hz'
  have hh : 2*x≤z := by
    obtain ⟨v,hv⟩ := hx
    have hv' : 2≤v := by
      by_contra! ho
      have := Nat.mul_le_mul_left x (show v≤1 by omega)
      omega
    rw [hv,Nat.mul_comm x]
    exact Nat.mul_le_mul_right _ hv'
  apply Nat.le_of_mul_le_mul_right _ (coface_free_pos (z:=z) hq' hx')
  rw [Nat.mul_right_comm (a (z-1)^_*_),Nat.mul_assoc (a (z-1)^_),
    face_trim_mul hq' hz' hx, Nat.mul_assoc (a (z-1)^_),quot,
    Nat.mul_assoc,Nat.mul_comm (Nat.gcd ..),cofaceFree,residual_mul]
  exact h.orbit_mixed_half hi hp hq hw hh

theorem Peak.orbit_mixed_rest (h : Peak p q z) (hi : 2≤ i)
    (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (hx : x∣z) (hl : x<z) (ha : a (z-1)^2≤a z)
    (he : a (q*z)=modulus (q*z)) :
    a (z-1)^(i-2)*Nat.gcd (a (q*x)) (a z)≤trimFuel q z x := by
  have hw' := positive (by omega : 0<z-1)
  have hz' := positive (by omega : 0<z)
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have h₁ := h.orbit_mixed_after (by omega : 0< i) hp hq hw hx hl
  have h₂ := Nat.pow_le_pow_left ha (i-1)
  rw [←Nat.pow_mul,show 2*(i-1)=i+(i-2) by omega,Nat.pow_add] at h₂
  have h₃ := Nat.mul_le_mul_right (a z) h₂
  rw [←Nat.pow_succ,show (i-1).succ=i by omega] at h₃
  have h₄ := le_trans (Nat.mul_le_mul_right _ h₃) h₁
  rw [Nat.mul_right_comm _ (a z)] at h₄
  have h₅ := Nat.le_of_mul_le_mul_right h₄ hz'
  rw [Nat.mul_assoc] at h₅
  exact le_trans (Nat.le_of_mul_le_mul_left h₅ (Nat.pow_pos hw')) (Nat.le_of_dvd
    (trim_fuel_pos hq') (trim_fuel_div h.pair.right (by omega) hx he))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_mixed_after
#print axioms A211384Rounding.Peak.orbit_mixed_rest
