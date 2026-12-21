import A211384Track22FiniteJointLossMildPair

/-!
# A uniform pair estimate for five and seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_mild_pair (h : Prior n) (hx : 0<x) (hn : p*x≤n)
    (hi : i∣x) (hj : j∣x) (hd : d∣x)
    (h₁ : 0<k) (h₂ : 0<m) (ho : ¬2∣k ∨ ¬2∣m)
    (ha : k≤p) (hb : m≤p) (hc : 3*m< i) (he : 3*k<j)
    (hf : p*d≤k*i) (hg : p*d≤m*j) (hl : m≤x/i) (ht : k≤x/j) :
    jointMildRise p x i*jointMildRise p x j≤a (p*x-1)*a (jointMildAt x d) := by
  have hr := Nat.mul_le_mul_right (jointMildAt x i) ha
  have hs := Nat.mul_le_mul_right (jointMildAt x j) hb
  have hi' := Nat.mul_lt_mul_of_pos_left (joint_mild_at hx hi).1 h₁
  have hj' := Nat.mul_lt_mul_of_pos_left (joint_mild_at hx hj).1 h₂
  unfold jointMildRise jointMildQ
  change Q p (jointMildAt x i)*a _*(Q p (jointMildAt x j)*a _)≤_
  rw [quot,quot]
  apply h.span_cover h₁ h₂ ho (by omega) (by omega)
    (joint_mild_at_le hx hi hd hf) (joint_mild_at_le hx hj hd hg)
    (joint_mild_high hi hc hl ha) _ hn
  rw [Nat.mul_comm k m]
  exact joint_mild_high hj he ht hb

theorem joint_mild_div (ha : i∣x) (hb : j∣x) (hc : Nat.Prime i) (hd : Nat.Prime j)
    (he : i≠j) (hx : 0<x) :
    j≤x/i := by
  exact Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hx ha) hc.pos)
    ((Nat.mul_dvd_mul_iff_left hc.pos).mp (by
      rw [Nat.mul_div_cancel' ha]
      exact ((Nat.coprime_primes hc hd).mpr he).mul_dvd_of_dvd_of_dvd ha hb))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_mild_pair
#print axioms A211384Rounding.joint_mild_div
