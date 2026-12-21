import A211384Track22OrbitArcWindow

/-!
# Reverse the order of the two products to remove the short interval hypothesis
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_gain (hxy : x < y) (hi : t*y < s*x)
    (hc : c*a y ≤ Q t y) :
    Q t y+c*(a y-a x) < Q s x := by
  have hh := gap (Nat.le_of_lt hi)
  have ht := term_mono (Nat.le_of_lt hxy)
  have hw := Nat.mul_le_mul_left (Q t y) ht
  rw [quot] at hw
  have hs := Nat.mul_le_mul_right (a y-a x) (Nat.le_trans (Nat.mul_le_mul_left c ht) hc)
  rw [Nat.mul_right_comm c (a x),Nat.mul_sub (Q t y),quot] at hs
  apply Nat.lt_of_mul_lt_mul_right (a:=a x)
  rw [Nat.add_mul,quot]
  omega

theorem orbit_bow_id (hr : r ≤ p) : (p-r)*(p+r)+r*r=p*p := by
  have h₁ := Nat.mul_le_mul_left p hr
  have h₂ := Nat.mul_le_mul_right r hr
  rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul,Nat.mul_comm r p]
  omega

theorem orbit_bow_order (hi : i < j) (hj : j ≤ p) :
    (p-j)*(p+j) < (p-i)*(p+i) := by
  have h₁ := orbit_bow_id hj
  have h₂ := orbit_bow_id (Nat.le_trans (Nat.le_of_lt hi) hj)
  have h₃ := Nat.mul_lt_mul_of_pos_left hi (by omega : 0 < j)
  have h₄ := Nat.mul_le_mul_right i (Nat.le_of_lt hi)
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_gain
#print axioms A211384Rounding.orbit_bow_id
#print axioms A211384Rounding.orbit_bow_order
