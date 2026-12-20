import A211384Track22OriginCornerOrderGrid
import A211384Track22StepJump

/-!
# Exponent transfer for all sources at one ordered step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerOrderAll (p q z t a k : Nat) :=
  p≠q ∧ (∃ x u, SideSource p z t x u) ∧ (∃ y v, SideSource q z t y v) ∧
    ∀ x u y v, SideSource p z t x u → SideSource q z t y v →
      CornerOrderGrid p q z t u v a k

theorem Peak.corner_orders_all (h : Peak p q z) (hz : 26≤z) (hc : ¬IsPrime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (ht : IsPrime t) (hd : t^(b+(c+k))∣lossDiv p q z) (hk : 0<k)
    (he : CornerPriorOrder p q z t b c) :
    CornerOrderAll p q z t (c+k) k := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := h.base
  obtain ⟨_,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  have hv := Nat.dvd_trans (Nat.dvd_trans (show t∣t^(b+(c+k)) by
    simpa using Nat.pow_dvd_pow t (by omega : 1≤b+(c+k))) hd)
    (loss_common hp (by omega : 0<z))
  obtain ⟨x,u,hu⟩ := side_source h.pair.left (by omega) ha ht (Nat.dvd_trans hv (Nat.gcd_dvd_left ..))
  obtain ⟨y,v,hw⟩ := side_source h.pair.right (by omega) hb ht (Nat.dvd_trans hv (Nat.gcd_dvd_right ..))
  refine ⟨?_,⟨x,u,hu⟩,⟨y,v,hw⟩,fun _ _ _ _ h₁ h₂=>corner_order_grid hp hq hz' hc h₁ h₂ ht hd hk he⟩
  intro hn
  subst q
  have hh := (corner_order_grid hp hp hz' hc hu hu ht hd hk he).1.gcd_eq_one
  rw [Nat.gcd_self] at hh
  have := hu.larger
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.corner_orders_all
