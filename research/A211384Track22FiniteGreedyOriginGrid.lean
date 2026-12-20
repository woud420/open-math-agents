import A211384Track22FiniteGreedyOriginWallet

/-!
# A common multiplier bill with exponent controlled by the index support alone
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originBoxes (p s : Nat) := ((originRadius p s).log2+1)^s

def originGridPower (p q s : Nat) := 4*(originBoxes p s*originBoxes q s)

theorem origin_grid_count (hz : 0<z) (hs : z.primeFactors.card≤s) (p q : Nat) :
    (originGrid p q z s).card≤originBoxes p s*originBoxes q s := by
  rw [originGrid,Finset.card_product]
  exact Nat.mul_le_mul (origin_layer_count hz hs _) (origin_layer_count hz hs _)

theorem Peak.origin_grid_single (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hn : ¬Nat.Prime z)
    (hc : 0<c) (hb : 0<b) (he : (2*(b^(2*z.log2-1)*c))^4≤a (z-1))
    (ho : z.primeFactors.card≤s) :
    ∃ w∈originGrid p q z s,
      a (z-1)<originCell p q z (originWallet p q z c s) b w^originGridPower p q s := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨_,ht,ht'⟩ := h.step_resets (by omega) (by omega) hs hf
  have hv := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')
  have hd : 0<originWallet p q z c s := Nat.mul_pos hc
    (Nat.mul_pos (origin_purse_pos hp' hz' _ _) (origin_purse_pos hq' hz' _ _))
  have hm : 0<∏ w∈originGrid p q z s,originCell p q z (originWallet p q z c s) b w := by
    apply Finset.prod_pos
    rintro ⟨i,j⟩ hw
    obtain ⟨hi,hj⟩ := origin_grid_row hz' hw
    exact origin_cell_pos hp' hq' hi.1 hj.1 _ _ _
  have h₁ := (origin_grid_paid hp.large hq.large hz' c b s).top hp hq hz' ht ht'
  have h₂ := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hb) hm) hd) h₁
  have h₃ := le_trans (corner_slot_limit hp.large hq.large hz') h₂
  by_contra! h₀
  have h₄ := joint_surge_room he
    (h.before.origin_purse hp h.base hv hn ho (originCancel p q z c))
    (h.before.origin_purse hq h.base hv hn ho (originCancel q p z c))
    (origin_joint_capacity (origin_grid_count hz' ho p q) (positive (by omega)) h₀)
  apply Nat.not_lt_of_ge _ (lt_of_lt_of_le hh (Nat.mul_le_mul_left 2 h₃))
  apply le_trans _ h₄
  unfold originWallet
  apply Nat.le_of_eq
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_grid_single
