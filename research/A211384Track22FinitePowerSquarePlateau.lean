import A211384Track22FinitePowerSquareReturn

/-!
# Exact products in the upper half

For X=a(p) prime and a(p²)=X², every term a(i) at least
X/2 with i<p has a(ip) = a(i)X. If i=s is an odd prime
with 2a(s)>X+1, the two interleaving multiples of s and s-1
force exact values on both sides of p.
-/

namespace A211384Rounding.PowerLoss

variable {p i s y z t : ℕ}

theorem plateau (hx : (a p).Prime) (he : a (p^2) = a p^2)
    (hi : 0 < i) (hl : i < p) (ha : a p ≤ 2*a i) :
    a (i*p) = a i*a p := by
  have ht := strict_index (Nat.mul_lt_mul_of_pos_right hl (by omega : 0 < p))
  rw [← sq p,he,sq,← quot i p] at ht
  have h := Nat.lt_of_mul_lt_mul_right ht
  have h₁ := scale_eq hx hi hl
  have h₂ := scale_pos hx hi hl
  have h₃ : scaleRatio p i < 2 := by
    by_contra! hh
    have := Nat.mul_le_mul_right (a i) hh
    omega
  rw [show scaleRatio p i = 1 by omega,Nat.one_mul] at h₁
  rw [← quot i p,← h₁]

theorem step_unique (h₁ : y ∣ t) (h₂ : y*z < t)
    (h₃ : t < y*z+2*y) : t = y*(z+1) := by
  obtain ⟨k,rfl⟩ := h₁
  have hk := Nat.lt_of_mul_lt_mul_left h₂
  rw [Nat.mul_comm 2,← Nat.mul_add] at h₃
  have hk' := Nat.lt_of_mul_lt_mul_left h₃
  rw [show k = z+1 by omega]

theorem plateau_start (hx : (a p).Prime) (he : a (p^2) = a p^2)
    (hs : s.Prime) (hs₃ : 3 ≤ s) (hl : s < p)
    (ha : a p+1 < 2*a s) :
    a ((s-1)*p) = a (s-1)*a p ∧ a (s*p) = a s*a p := by
  have h := prime_step (prime_iff.mpr hs) hs₃
  exact ⟨plateau hx he (by omega) (by omega) (by omega),
    plateau hx he hs.pos hl (by omega)⟩

theorem plateau_neighbor (hs : s.Prime) (hs₃ : 3 ≤ s) (hl : s < p)
    (ha : a p+1 < 2*a s)
    (h₁ : a ((s-1)*p) = a (s-1)*a p) (h₂ : a (s*p) = a s*a p) :
    a ((s-1)*(p+1)) = a (s-1)*(a p+1) := by
  have h₃ := prime_step (prime_iff.mpr hs) hs₃
  have h₄ := strict_index (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self p)
    (by omega : 0 < s-1))
  have h₅ := strict_index (show (s-1)*(p+1) < s*p by
    rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left p hs.pos
    omega)
  rw [h₁] at h₄
  rw [h₂,h₃,Nat.add_mul,Nat.one_mul] at h₅
  exact step_unique
    (divides (Nat.dvd_mul_right ..)) h₄ (by omega)

theorem plateau_above (hx : (a p).Prime) (he : a (p^2) = a p^2)
    (hs : s.Prime) (hs₃ : 3 ≤ s) (hl : s < p)
    (ha : a p+1 < 2*a s) :
    a ((s-1)*(p+1)) = a (s-1)*(a p+1) := by
  obtain ⟨h₁,h₂⟩ := plateau_start hx he hs hs₃ hl ha
  exact plateau_neighbor hs hs₃ hl ha h₁ h₂

theorem plateau_below (hp : p.Prime) (hx : (a p).Prime)
    (he : a (p^2) = a p^2) (hs : s.Prime) (hs₃ : 3 ≤ s) (hl : s < p)
    (ha : a p+1 < 2*a s) :
    a (s*(p-1)) = a s*a (p-1) := by
  obtain ⟨h₁,h₂⟩ := plateau_start hx he hs hs₃ hl ha
  have h₃ := prime_step (prime_iff.mpr hs) hs₃
  have h₄ := strict_index (show (s-1)*p < s*(p-1) by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_left p hs.pos
    omega)
  have h₅ := strict_index (Nat.mul_lt_mul_of_pos_left (show p-1 < p by omega) hs.pos)
  rw [h₁] at h₄
  rw [h₂] at h₅
  have h₆ := prime_step (prime_iff.mpr hp) (by omega)
  have hv := divides (Nat.dvd_mul_right s (p-1))
  have hw : a s ∣ a s*a p - a (s*(p-1)) := Nat.dvd_sub (Nat.dvd_mul_right ..) hv
  have heq : a s*a p = a (s-1)*a p+a p := by rw [h₃,Nat.add_mul,Nat.one_mul]
  have h := step_unique hw
    (z:=0) (by rw [Nat.mul_zero];omega) (by rw [Nat.mul_zero];omega)
  rw [Nat.mul_one] at h
  rw [h₆,Nat.mul_add,Nat.mul_one] at h₅ h
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.plateau_above
#print axioms A211384Rounding.PowerLoss.plateau_below
