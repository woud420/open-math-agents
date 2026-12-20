import A211384Track22FiniteCornerCube

/-!
# A three-term comparison for least prime seven or larger
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.corner_three_fit (h : Prior n) (hp : IsPrime p) (hr : IsPrime r)
    (hl : 7≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hx : 0<x)
    (hd : p*(r*(s*(t*x)))≤420*y) (hn : 420*y<n) :
    a (p*(s*(t*x)))*a (p*(r*(t*x)))*a (p*(r*(s*x)))≤
      a (231*y)*a (165*y)*a (s*(t*x)) := by
  have hr' := lane_small_prime hr (by omega)
  obtain ⟨j,k,⟨h₁,h₂,h₃,_,h₄,h₅⟩,h₆,h₇⟩ := corner_fit_pair hp hr hl hi (by omega)
  have ht := Nat.mul_le_mul (by omega : 2≤s) (Nat.mul_le_mul (by omega : 1≤t) hx)
  have h₈ := Nat.mul_le_mul_right (s*(t*x)) h₅
  have h₉ := Nat.mul_le_mul_right (s*(t*x)) h₇
  simp only [Nat.mul_assoc] at h₈ h₉
  rw [Nat.mul_left_comm k j (j*(s*(t*x)))] at h₉
  have ha := h.corner_cube (by omega : 1<s*(t*x)) h₁ h₂ h₃ h₆ (by omega) (by omega)
  have hb := Nat.mul_le_mul_right (s*(t*x)) h₄
  rw [Nat.mul_assoc] at hb
  have hc := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (t*x) (Nat.le_of_lt hj))
  have he := Nat.mul_le_mul_left p (Nat.mul_le_mul_left r
    (Nat.mul_le_mul_right x (Nat.le_of_lt hk)))
  rw [Nat.pow_succ,Nat.pow_two] at ha
  exact Nat.le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul (term_mono hb) (term_mono (Nat.le_trans hc hb)))
    (term_mono (Nat.le_trans he (Nat.le_trans hc hb)))) (Nat.le_trans ha
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))))

end A211384Rounding
#print axioms A211384Rounding.Prior.corner_three_fit
