import A211384Track22ActualLate

/-!
# Variable bounds from the largest earlier ratio
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem peak_price (hi : 2 ≤ i) (hl : i ≤ l) (hx' : x < b^(l+1))
    (hm : ∀ t, i ≤ t → t ≤ l → R b t ≤ u)
    (hc : c*a (b^i) ≤ u^(i-2)) (hc' : 0 < c) :
    c*a x < u^(l-1) := by
  have ha := upper_run b i (l+1-i) u fun t ht hu' => hm t ht (by omega)
  rw [show i+(l+1-i)=l+1 by omega] at ha
  have hs := gap hx'.le
  have ht := Nat.mul_lt_mul_of_pos_left
    ((show a x < a (b^(l+1)) by omega).trans_le ha) hc'
  rw [Nat.mul_left_comm] at ht
  have hj := ht.trans_le (Nat.mul_le_mul_left _ hc)
  rwa [←Nat.pow_add,show l+1-i+(i-2)=l-1 by omega] at hj

theorem split_peak (hb : 1 < b) (hi : 2 ≤ i)
    (hx : b^i ≤ x) (hy : x ≤ y) (hs : a (x*y) ≤ c*a x*a y) :
    ∃ k, i ≤ k ∧ k ≤ Nat.log b x ∧
      (∀ t, i ≤ t → t ≤ Nat.log b x → R b t ≤ R b k) ∧
      (R b k^(i-2) < c*a (b^i) ∨ ∃ j, Nat.log b y < j ∧
        j < Nat.log b x + Nat.log b y ∧ R b j < R b k) := by
  obtain ⟨hl,h₁,h₂⟩ := power_window hb hx
  obtain ⟨_,h₃,h₄⟩ := power_window hb (hx.trans hy)
  have hh := (Nat.pow_pos (show 0 < b by omega)).trans_le hx
  obtain ⟨k,hk,hk',hm⟩ := largest b hl
  refine ⟨k,hk,hk',hm,or_iff_not_imp_left.mpr fun hc => ?_⟩
  have hc' : 0 < c := by
    by_contra! he
    have := positive (Nat.mul_pos hh (hh.trans_le hy))
    rw [show c=0 by omega,Nat.zero_mul,Nat.zero_mul] at hs
    omega
  exact late_low hb (by omega) h₁ h₃ h₄
    (peak_price hi hl h₂ hm (le_of_not_gt hc) hc') hs

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.peak_price
#print axioms A211384Rounding.LastFall.split_peak
