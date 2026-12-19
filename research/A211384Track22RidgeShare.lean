import A211384Track22RidgeReset

/-!
# The shared condition implies the one-sided estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem ridge_price_cost (hs : x*d≤k*y) (hk : 2*k≤u)
    (hu : u*b≤x+k*b) :
    ridgePrice x y k d u*b ≤ ((x+k*b)*(y+d*b))*(u-k) := by
  have hv : (u-k)*b≤x := by rw [Nat.sub_mul];omega
  have hw : k*(d*b)≤(u-k)*y := by
    have hi := Nat.le_trans (Nat.mul_le_mul_right d
      (Nat.le_trans (Nat.mul_le_mul_right b (by omega : k≤u-k)) hv)) hs
    rw [Nat.mul_assoc k, Nat.mul_comm b d] at hi
    exact Nat.le_trans hi (Nat.mul_le_mul_right y (by omega : k≤u-k))
  have he : ((x+k*b)*(y+d*b))*(u-k) =
      ridgePrice x y k d u*b+(x-(u-k)*b)*((u-k)*y-k*(d*b)) := by
    unfold ridgePrice
    generalize hi : u-k=i at *
    generalize hj : x-i*b=j at *
    generalize hl : i*y-k*(d*b)=l at *
    have hi' : u=i+k := by omega
    have hj' : x=j+i*b := by omega
    have hl' : i*y=l+k*(d*b) := by omega
    rw [hi',hj']
    grind
  rw [he]
  exact Nat.le_add_right _ _

theorem ridge_of_cost {g T L : Nat} (h₀ : 0<k) (hs : x*d≤k*y) (hk : k*b≤x)
    (hl : T*((x+k*b)*(y+d*b))<L*b) :
    ridgeBound x y k d (side x k g b) T L := by
  refine ⟨hs,?_,?_⟩
  · intro hu
    have hh := ridge_price_cost hs hu (scaled_upper ..)
    have hi := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left T hh)
      (by rw [←Nat.mul_assoc];exact Nat.mul_lt_mul_of_pos_right hl (by omega : 0<side x k g b-k))
    rw [←Nat.mul_assoc T,Nat.mul_right_comm L] at hi
    exact Nat.lt_of_mul_lt_mul_right hi
  · intro _
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    refine Nat.lt_of_le_of_lt ?_ hl
    rw [show T*(k*(2*y))*b=T*((2*(k*b))*y) by ac_rfl]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

theorem Crossing.ridge_of_share (h : Crossing p q z) (hs : share p q z (a (z-1)+2)) :
    (test p q z).oneSided (a (z-1)+2) := by
  obtain ⟨hp,hq⟩ := h.share_small hs
  have hl := h.share_low (by omega) hs
  simp only [Test.cost,envelope,test] at hl
  rcases Nat.le_total (a (p*z-1)*K q z) (K p z*a (q*z-1)) with he|he
  · exact .inl (ridge_of_cost (pitch_pos h.hp (by have := h.hz;omega)) he hp hl)
  rw [Nat.mul_comm (_+_) (_+_)] at hl
  rw [Nat.mul_comm (K p z),Nat.mul_comm _ (K q z)] at he
  exact .inr (ridge_of_cost (pitch_pos h.hq (by have := h.hz;omega)) he hq hl)

end A211384Rounding
#print axioms A211384Rounding.ridge_price_cost
#print axioms A211384Rounding.ridge_of_cost
#print axioms A211384Rounding.Crossing.ridge_of_share
