import A211384Track22FiniteGreedyOriginUnused

/-!
# The signed distances from a rational multiple of the top slot count
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originNear (p q z x y u : Nat) :=
  x*(slots p q z+1)≤y*multiplier (p*q*z)+u ∧
  y*multiplier (p*q*z)≤x*slots p q z+u

theorem origin_distance_le {A B C J S E : Nat} (hc : C∣A) (hd : C∣B)
    (he : A≠B) (hl : J*E<S) (hu : S≤(J+1)*E)
    (ha : A=x*S) (hb : B=y*m*E)
    (h₁ : x*(J+1)≤y*m+u) (h₂ : y*m≤x*J+u) : C≤u*E := by
  have hv := Nat.mul_le_mul_right E h₁
  have hw := Nat.mul_le_mul_right E h₂
  rw [Nat.add_mul,Nat.mul_assoc x] at hv hw
  have hx := Nat.mul_le_mul_left x hu
  have hy := Nat.mul_le_mul_left x hl.le
  rcases lt_or_gt_of_ne he with he|he
  · exact le_trans (Nat.le_of_dvd (by omega : 0<B-A) (Nat.dvd_sub hd hc)) (by omega)
  exact le_trans (Nat.le_of_dvd (by omega : 0<A-B) (Nat.dvd_sub hc hd)) (by omega)

theorem Peak.origin_exact_ratio (h : Peak p q z) :
    x*requirement p q z=y*multiplier (p*q*z)*cornerNum p q z ↔
      x*Q p z=y*Q p (q*z) := by
  have hp := h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  have aux (a b c : Nat) (hc : 0<c) : a=b ↔ a*c=b*c := ⟨fun h=>by rw [h],
    fun h=>Nat.eq_of_mul_eq_mul_right hc h⟩
  rw [aux _ _ _ (q_pos (Nat.zero_lt_of_lt hp) hz),
    Nat.mul_assoc (y*_),corner_num_cross hp hq hz, Nat.mul_right_comm x,
    Nat.mul_left_comm (y*_),Nat.mul_assoc y (multiplier _),
    ←corner_num_greedy hp hq hz,Nat.mul_comm (requirement ..),
    ←aux _ _ _ (requirement_pos (Nat.zero_lt_of_lt hp) hq hz)]

end A211384Rounding
#print axioms A211384Rounding.origin_distance_le
#print axioms A211384Rounding.Peak.origin_exact_ratio
