import A211384Track22OriginCornerOrders

/-!
# Every minimal source gives the same grid of residual powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerPriorOrder (p q z t b c : Nat) :=
  FirstSupport p q z (t^(b+1)) ∧
    ∀ r s w, 1<r → 1<s → z=r*(s*w) → ¬t^(c+1)∣lossDiv r p (q*w)

def CornerOrderGrid (p q z t u v a k : Nat) :=
  Nat.Coprime u v ∧ ∀ r s, 1<r → 1<s → r∣u → s∣v →
    ∃ w, z=r*(s*w) ∧ t^a∣lossDiv p r (q*(s*w)) ∧ t^a∣lossDiv q s (p*(r*w)) ∧
      t^k∣lossDiv r s (p*(q*w))

theorem corner_order_grid (hp : 0<p) (hq : 0<q) (hz : 1<z) (hc : ¬IsPrime z)
    (ha : SideSource p z t x u) (hb : SideSource q z t y v)
    (ht : IsPrime t) (hd : t^(b+(c+k))∣lossDiv p q z) (hk : 0<k)
    (hf : CornerPriorOrder p q z t b c) :
    CornerOrderGrid p q z t u v (c+k) k := by
  have he := corner_disjoint hp hq hz hc ha hb
    (Nat.dvd_trans (Nat.pow_dvd_pow t (by omega : b+1≤b+(c+k))) hd) hf.1
  refine ⟨he,?_⟩
  intro r s hr hs h₃ h₄
  have hg := coprime_sub h₃ (coprime_sub h₄ he.symm).symm
  obtain ⟨w,hw⟩ := hg.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_trans h₃ (show u∣z from ⟨x,ha.base⟩)) (Nat.dvd_trans h₄ (show v∣z from ⟨y,hb.base⟩))
  rw [Nat.mul_assoc] at hw
  have hw' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (by omega : 0<r*(s*w)))
  have hi := lt_index hs hw'
  have hj := lt_index hr hw'
  have he' : z=s*(r*w) := hw.trans (Nat.mul_left_comm ..)
  exact ⟨w,hw,corner_orders hp hq ha hb ht hd hr hs h₃ h₄ hw
    (hf.1 _ (by omega) (by rw [hw];exact Nat.dvd_mul_left ..)
      (by rw [hw];exact lt_index hr (by omega))) (hf.2 _ _ _ hr hs hw)
    (hf.1 _ (by omega) (by rw [he'];exact Nat.dvd_mul_left ..)
      (by rw [he'];exact lt_index hs (by omega)))⟩

end A211384Rounding
#print axioms A211384Rounding.corner_order_grid
