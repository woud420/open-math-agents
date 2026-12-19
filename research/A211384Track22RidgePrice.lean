import A211384Track22RidgeBase

/-!
# An explicit estimate from a single rounded quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- Choose the side for which x/k is the smaller width. -/
def ridgePrice (x y k d u : Nat) := u*((u-k)*y+x*d)

theorem ridge_price_mono {U : Nat} (hs : x*d≤k*y) (hk : 2*k≤u) (hu : u≤U) :
    ridgePrice x y k d u*(U-k) ≤ ridgePrice x y k d U*(u-k) := by
  have hh : k*(x*d) ≤ (U-k)*(u-k)*y := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left k hs) (Nat.mul_le_mul
      (by omega) (Nat.mul_le_mul_right _ (by omega)))
  have h₁ := Nat.mul_le_mul_left (U-u) hh
  have ha : k≤u := by omega
  have hb : k≤U := by omega
  have he : (U-u)*(k*(x*d)) + ridgePrice x y k d U*(u-k) =
      (U-u)*((U-k)*(u-k)*y) + ridgePrice x y k d u*(U-k) := by
    unfold ridgePrice
    generalize hi : (u-k)=i, hj : (U-k)=j, hm : (U-u)=m
    have h₁ : u=k+i := by omega
    have h₂ : U=k+j := by omega
    have h₃ : j=i+m := by omega
    rw [h₁,h₂,h₃]
    grind
  omega

theorem ridge_price_bound {U : Nat} (hs : x*d≤k*y) (hk : 0<k)
    (hu : 2*k≤u) (hl : u≤U) (ha : (u-k)*t≤x) (hb : v*t≤y+d*t) :
    u*v*t*(U-k) ≤ ridgePrice x y k d U := by
  have hi := Nat.le_trans (Nat.mul_le_mul_left (u-k) hb)
    (show (u-k)*(y+d*t)≤(u-k)*y+x*d by
      rw [Nat.mul_add,Nat.mul_left_comm _ d,Nat.mul_comm d]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _)
  have hh := Nat.mul_le_mul_left u hi
  rw [show u*((u-k)*(v*t))=u*v*t*(u-k) by ac_rfl] at hh
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<u-k)
  rw [Nat.mul_right_comm _ (U-k)]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hh) (ridge_price_mono hs hu hl)

end A211384Rounding
#print axioms A211384Rounding.ridge_price_mono
#print axioms A211384Rounding.ridge_price_bound
