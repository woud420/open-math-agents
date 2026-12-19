import A211384Track22FixSeventeenQR

/-!
# Choosing the dyadic range and last multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

structure FixPlan (p k m : Nat) : Prop where
  lower : 3≤m
  upper : m≤5
  room : 5*2^k≤p
  span : p≤(2*m)*2^k
  slack : (3*m)*2^k<2*p

theorem fix_plan (hp : 5≤p) : ∃ k m, FixPlan p k m := by
  let k := (p/5).log2
  have hi : 2^k≤p/5 := Nat.log2_self_le (by omega)
  have hj : p/5<2^k*2 := by
    rw [← Nat.pow_succ]
    exact Nat.lt_log2_self
  by_cases h₁ : p≤6*2^k
  · exact ⟨k,3,by decide,by decide,by omega,by omega,by omega⟩
  by_cases h₂ : p≤8*2^k
  · exact ⟨k,4,by decide,by decide,by omega,by omega,by omega⟩
  exact ⟨k,5,by decide,by decide,by omega,by omega,by omega⟩

theorem Prior.fix_last_window (h : Prior n) (hm : 0<m) (hx : 1<x)
    (hz : 1<z) (hl : m*(z+2*x)≤2*t) (hr : m*(t+2*x)≤c*z) (ha : t≤3*z)
    (hh : c*(3*z)≤y) (hn : y<n) (hc : Q 2 t≤b) :
    Q m x^2*a t≤b*a y := by
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<x) (by omega : 0<z)
  have ht := Nat.le_mul_of_pos_left (z+2*x) hm
  obtain ⟨j,hj,hv,h₃,h₄⟩ := odd_above (by omega : 0<x) (by omega : 0<t)
  have he := Nat.le_mul_of_pos_left (t+2*x) hm
  have hh' := hh
  rw [Nat.mul_left_comm] at hh'
  have h₅ := Nat.le_trans (Nat.mul_le_mul_left m (Nat.le_of_lt h₂)) hl
  have h₆ := Nat.le_trans (Nat.mul_le_mul_left m (Nat.le_of_lt h₄)) hr
  have h₇ := h.row hm hi hx (.inr ho) (by omega)
  have h₈ := h.row hm hj hx (.inr hv) (by omega)
  have h₉ := h.row (by
    by_cases hs : c=0
    · rw [hs,Nat.zero_mul] at hr;omega
    omega : 0<c) (by decide : 0<3) hz (.inr (by decide)) (by omega)
  have hu := Nat.le_trans (Nat.mul_le_mul h₈ h₇)
    (Nat.le_trans (tri_overlap (by omega) h₁ h₅ h₃ h₆ hc) (Nat.mul_le_mul_left _ h₉))
  rw [Nat.pow_two]
  have hw := Nat.mul_le_mul hu (term_mono ha)
  rw [Nat.mul_assoc b,quot] at hw
  exact Nat.le_trans hw (Nat.mul_le_mul_left _ (term_mono hh))

end A211384Rounding
#print axioms A211384Rounding.fix_plan
#print axioms A211384Rounding.Prior.fix_last_window
