import A211384Track22FiniteFourConsec

/-!
# Two paired comparisons when all odd primes exceed three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.four_pair (h : Prior n) (hn : 2*x≤n) (hi : x=p*i) (hk : x=s*k)
    (hp : IsPrime p) (hl : 5≤p) (hs : 11≤s) (ho : p<s)
    (hv : 5≤ i) (hw : 0<k) :
    a (4*i)*a (4*k)≤a (2*x-1)*a i := by
  have ha := Nat.mul_le_mul_right k (by omega : p+1≤s)
  rw [Nat.succ_mul,←hk] at ha
  have hb := Nat.le_of_mul_le_mul_left (by omega : p*k≤p*i) (by omega : 0<p)
  have hc := Nat.mul_le_mul_right k hs
  rw [←hk] at hc
  rcases lane_small_prime hp (by omega) with rfl|rfl|ht
  · have ht := h.product (by decide : 0<5) (by decide : 0<2)
      (by omega : 1< i-1) (.inl (by decide)) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))
      (Nat.le_trans ht (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega))))
  · have ht := h.product (by decide : 0<4) (by decide : 0<3)
      (by omega : 1< i) (.inr (by decide)) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))
      (Nat.le_trans ht (Nat.mul_le_mul_right _ (term_mono (by omega))))
  have hf := Nat.mul_le_mul_right i (by omega : 11≤p)
  have hm := h.product (by decide : 0<4) (by decide : 0<5)
    (by omega : 1< i) (.inr (by decide)) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (term_mono (by omega))))

theorem Prior.four_limit (h : Prior n) (hn : 2*x≤n) (hi : x=p*i) (hj : x=r*j)
    (hk : x=s*k) (hm : x=t*m) (hp : IsPrime p) (hr : IsPrime r)
    (hl : 5≤p) (ha : p<r) (hb : r<s) (hc : s<t) (hd : 11≤s)
    (hv : 5≤ i) (hw : 5≤j) (hu : 0<k) (hy : 0<m) :
    FourLimit x i j k m := by
  have h₁ := h.four_pair hn hi hk hp hl hd (by omega) hv hu
  have h₂ := h.four_pair hn hj hm hr (by omega) (by omega) (by omega) hw hy
  unfold FourLimit
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul h₁ h₂) (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.four_pair
#print axioms A211384Rounding.Prior.four_limit
