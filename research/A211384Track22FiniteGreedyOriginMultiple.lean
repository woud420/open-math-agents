import A211384Track22FiniteGreedyOriginDistance

/-!
# Only exact ratios can avoid the large denominator test near a rational slope
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_near (h : Peak p q z) (hv : originNear p q z x y u)
    (he : x*Q p z≠y*Q p (q*z)) :
    slots p q z<u*lossDiv p q z := by
  obtain ⟨hl,hu⟩ := corner_num_slots h.pair.left.large h.pair.right.large
    (Nat.zero_lt_of_lt h.base)
  have hc : originPaid p q z≤u*cornerNum p q z := origin_distance_le
    (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left ..) _)
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right ..) _) _)
    (fun hv=>he (h.origin_exact_ratio.mp hv)) hl hu rfl rfl hv.1 hv.2
  have h₀ := Nat.mul_le_mul_left (lossDiv p q z) hc
  rw [h.origin_paid.2.2,←Nat.mul_assoc,Nat.mul_comm (lossDiv ..)] at h₀
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hl h₀)

theorem Peak.origin_close_loss (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hb : 3≤b) (he : 16*jointBill z b u d^4≤a (z-1))
    (hv : originNear p q z x y u) :
    x*Q p z=y*Q p (q*z) ∨ OriginPowerAt p q z b (originPaid p q z) d (fun w=>w∣lossDiv p q z) := by
  by_cases hx : x*Q p z=y*Q p (q*z)
  · exact .inl hx
  apply Or.inr
  apply h.origin_true
  apply h.origin_normalized hz hs hf hh hj hb h.origin_paid.1 _ he
  rw [←h.origin_paid.2.2,Nat.mul_comm (lossDiv ..),Nat.mul_assoc,Nat.mul_comm (lossDiv ..)]
  exact Nat.mul_le_mul_left _ (h.origin_near hv hx)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_near
#print axioms A211384Rounding.Peak.origin_close_loss
