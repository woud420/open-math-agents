import A211384Track22FiniteFourThree

/-!
# Only four supports survive both resets at a high jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def FourCorner (p r s t : Nat) :=
  p=3 ∧ r=5 ∧ s=7 ∧ (t=11 ∨ t=13 ∨ t=17 ∨ t=19)

theorem Prior.four_strict (h : Prior n) (hn : 2*x≤n) (hc : FourOddSupport p r s t x)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hl : 3≤p) (ha : p<r) (hb : r<s) (hd : s<t)
    (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m)
    (hv : 5≤ i) (hw : 5≤j) (hu : 8≤k) (hy : 0<m)
    (he : a (2*x)=modulus (2*x)) (hf : a (2*(2*x))=modulus (2*(2*x)))
    (hh : a (2*x-1)^3<8*a (2*(2*x))) : FourCorner p r s t := by
  have hx : 0<x := by rw [hi]; exact Nat.mul_pos (by omega) (by omega)
  have h₁ := lane_small_prime hr (by omega)
  have h₂ := lane_small_prime hs (by omega)
  have h₃ := lane_small_prime ht (by omega)
  have h₄ := odd_prime_not_even hp hl
  by_contra hn'
  have hh' : a (2*(2*x))*(a k*a m)≤a (2*x-1)^3 := by
    by_cases hh₁ : p=3
    · subst p
      have hd' : s=7 → 23≤t := by unfold FourCorner at hn';omega
      have h₅ := h.four_three hn hi hj hk hm hr hs (by omega) hb hd hd' hw (by omega) hy
      have h₆ := hc.consecutive (by omega) (by omega) (by omega) (by omega)
        hx hi hj hk hm he hf
      apply Nat.le_of_mul_le_mul_right _
        (Nat.mul_pos (positive (by omega : 0< i)) (positive (by omega : 0<j)))
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₆ h₅)
    exact hc.upper hp.large hr.large hs.large ht.large hx hi hj hk hm he hf
      (h.four_limit hn hi hj hk hm hp hr (by omega) ha hb hd (by omega) hv hw (by omega) hy)
  have h₅ := above (by omega : 1<k)
  have h₆ := Nat.le_trans (by omega : 8≤a k) (Nat.le_mul_of_pos_right _ (positive hy))
  rw [Nat.mul_comm 8] at hh
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ h₆) hh') hh

end A211384Rounding
#print axioms A211384Rounding.Prior.four_strict
