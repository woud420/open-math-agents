import A211384Track22OffsetLAtPrime
import A211384Track22OffsetLWide

/-!
# A prime in the constant interval is impossible
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option exponentiation.threshold 600001 in
theorem OffsetFlat.clash (h : OffsetFlat z w) (hn : Prior n)
    (hz : 24≤z) (hm : 6*z≤v) (hb : 10000000000≤v)
    (hw : 576*(5*v^300000*z)^5≤w) (hl : w*z<n)
    (hp : IsPrime p) (ha : 2*v^300000*z<p) (hc : p≤2*(2*v^300000*z)) :
    False := by
  have hr : 3*z≤v^300000*z := Nat.mul_le_mul_right _
    (Nat.le_trans (by omega : 3≤v)
      (by have hh := Nat.pow_le_pow_right (by omega : 0<v) (by decide : 1≤300000)
          rw [Nat.pow_one] at hh
          exact hh))
  rw [Nat.mul_assoc] at ha hc
  rw [Nat.mul_assoc 5 _ z] at hw
  have h₁ := (h.rough_tail hn hz hm hb hw hl (by rw [Nat.mul_assoc];omega : 2*v^300000*z≤p-1)
    (by omega)).2
  have h₂ := (h.rough_tail hn hz hm hb hw hl (by rw [Nat.mul_assoc];omega : 2*v^300000*z≤p+1)
    (by omega)).2
  exact h.bend hn (by omega) hp (by omega) (by omega) hw hl h₁ h₂

end A211384Rounding
#print axioms A211384Rounding.OffsetFlat.clash
