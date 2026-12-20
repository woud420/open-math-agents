import A211384Track22FiniteCornerFitLow

/-!
# Two deletion comparisons for least prime three or five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.corner_small (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (ha : 3≤p) (hl : p<7) (hi : p<r) (hj : r<s) (hk : s<t) (hx : 0<x)
    (hd : p*(r*(s*(t*x)))≤420*y) (hn : 420*y<n) :
    a (p*(s*(t*x)))*a (p*(r*(t*x)))*a (p*(r*(s*x)))≤
      a (231*y)*a (105*y)*a (s*(t*x)) := by
  obtain ⟨j,k,h₁,h₂,h₃,h₄,h₅,h₆⟩ := corner_fit_low hp hr hs ht ha hl hi hj hk
  have hv := lane_small_prime hr (by omega)
  have hu := Nat.mul_le_mul (by omega : 2≤s) (Nat.mul_le_mul (by omega : 1≤t) hx)
  have h₇ := Nat.mul_le_mul_right (s*(t*x)) h₆
  have h₈ := Nat.mul_le_mul_right (t*x) h₄
  have h₉ := Nat.mul_le_mul_right (s*x) h₅
  have h₁₀ := Nat.mul_le_mul_right (p*(s*(t*x))) (by omega : 5≤r)
  simp only [Nat.mul_assoc] at h₇ h₈ h₉
  rw [Nat.mul_left_comm t s] at h₉
  rw [Nat.mul_left_comm r p] at h₁₀
  have hb := h.product h₁ h₂ (by omega : 1<s*(t*x)) h₃ (by omega)
  have hc := Nat.le_trans (Nat.mul_le_mul (term_mono h₈) (term_mono h₉))
    (Nat.le_trans hb (Nat.mul_le_mul_right _ (term_mono (by omega : j*(k*(s*(t*x)))≤231*y))))
  have he := Nat.mul_le_mul (term_mono (by omega : p*(s*(t*x))≤105*y)) hc
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans he (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.corner_small
