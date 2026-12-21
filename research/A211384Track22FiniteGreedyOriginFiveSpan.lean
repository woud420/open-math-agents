import A211384Track22FiniteGreedyOriginFiveRoom

/-!
# Buying the last triple in two stages
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_tail_pair (h : Prior n) (hp : 1<p) (hx : 0<x)
    (ht : p<t) (hu : t<u) (hv : u<v) (hw : v<w) (hb : p*p≤x)
    (hk : 0<k) (hm : 0<m) (ho : ¬2∣k ∨ ¬2∣m)
    (hl : p*t≤k*v) (hr : p*t≤m*w) (h₁ : m*p*u<j*v) (h₂ : k*p*u<j*w)
    (ha : k≤p) (hb' : m≤p) (hn : j*(v*(w*(t*x)))≤n) :
    a (p*(u*(w*(t*x))))*a (p*(u*(v*(t*x))))≤a (j*(v*(w*(t*x)))-1)*a (u*(v*(w*x))) := by
  have hh := Nat.mul_pos (show 0<t by omega) hx
  have hh₁ := Nat.mul_pos (show 0<w by omega) hh
  have hh₂ := Nat.mul_pos (show 0<v by omega) hh
  have hh₃ := Nat.le_mul_of_pos_right u hh₁
  have he : k*m≤x := le_trans (Nat.mul_le_mul ha hb') hb
  apply h.span_cover hk hm ho
  · have := Nat.le_mul_of_pos_left (u*(w*(t*x))) (by omega : 0<p)
    omega
  · exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hh₂)
  · exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul_right (u*(w*x)) hl)
      (le_of_eq (by ac_rfl)))
  · exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul_right (u*(v*x)) hr)
      (le_of_eq (by ac_rfl)))
  · exact origin_tail_region h₁ (le_trans he (le_trans
      (Nat.le_mul_of_pos_left _ (by omega : 0<t)) (Nat.le_mul_of_pos_left _ (by omega))))
  · rw [Nat.mul_left_comm v w,Nat.mul_comm k m]
    rw [Nat.mul_comm k m] at he
    exact origin_tail_region h₂ (le_trans he (le_trans
      (Nat.le_mul_of_pos_left _ (by omega : 0<t)) (Nat.le_mul_of_pos_left _ (by omega))))
  exact hn

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_tail_pair
