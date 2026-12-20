import A211384Track22FiniteFourCost

/-!
# Checking the short initial range of the corner estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 180000000 in
theorem corner_short : 8*a 2100≤a 231*a 165*a 105 := by
  have ht : 8*psget (pscompute 2866) 2100≤
      psget (pscompute 2866) 231*psget (pscompute 2866) 165*psget (pscompute 2866) 105 := by
    decide +kernel
  rwa [pscompute_get pack_certificate.1 (by decide : 2100<2869),
    pscompute_get pack_certificate.1 (by decide : 231<2869),
    pscompute_get pack_certificate.1 (by decide : 165<2869),
    pscompute_get pack_certificate.1 (by decide : 105<2869)] at ht

theorem corner_size (hy : 0<y) (hu : a (231*y)*a (165*y)*a (105*y)<8*a (420*y)) :
    6≤y := by
  by_contra! he
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ (term_mono
    (by omega : 420*y≤2100))) (Nat.le_trans corner_short (Nat.mul_le_mul (Nat.mul_le_mul
    (term_mono (by omega : 231≤231*y)) (term_mono (by omega : 165≤165*y)))
    (term_mono (by omega : 105≤105*y))))) hu

end A211384Rounding
#print axioms A211384Rounding.corner_short
#print axioms A211384Rounding.corner_size
