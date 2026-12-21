import A211384Track22OrbitTightDecompose
import A211384Track22Residual

/-!
# An arithmetic exclusion interval for the product at every earlier unit step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OrbitBand.avoid (h : OrbitBand k n b)
    (hl : k ≤ t*(q-1)) (hr : t*q < n) (hb : b ≤ a (q-1))
    (hq : a q = a (q-1) + 1) (hp : 1 < q) (ht : 0 < t) :
    a n ≤ (b-1)*a (q-1)+b ∨
      residual (a t) (a (q-1)*a q)*(a (q-1)*a q) + a t*a q < a n := by
  obtain ⟨d,z,hz,hw,he,ha,hf,hu,_⟩ := h.split hl hr hb hq hp
  have hv := quot t q
  rw [hu, Nat.add_mul, Nat.mul_assoc] at hv
  by_cases hd : d = 0
  · left
    rw [hd, Nat.zero_mul, Nat.zero_add] at hv
    have hg := h.small
    have hh := term_mono hl
    have hh' := Nat.mul_le_mul_right (a (q-1)) (show z ≤ b-1 by omega)
    rw [hq, Nat.mul_add, Nat.mul_one] at hv
    omega
  right
  rw [Nat.mul_assoc] at ha
  have hs := Nat.le_of_dvd (by omega : 0 < d) ((residual_spec (positive ht)).mpr ha)
  have := Nat.mul_le_mul_right (a (q-1)*a q) hs
  have := Nat.mul_le_mul_right (a q) (Nat.le_of_dvd (by omega : 0 < z) he)
  have := gap (Nat.le_of_lt hr)
  omega

end A211384Rounding
#print axioms A211384Rounding.OrbitBand.avoid
