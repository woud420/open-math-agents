import A211384Track22FiniteEndSmallStart

/-!
# Three disjoint shifted intervals within five sixths of the modulus
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SmallLane (r s t k m : Nat) :=
  0<k ∧ 0<m ∧ ¬2∣k ∧ ¬2∣m ∧ 2*s≤k*t ∧ 2*k*r≤m*s ∧ 6*m≤5*r

theorem Prior.small_lane (h : Prior n) (hr : 3≤r) (hs : 3≤s) (ht : 1<t) (hx : 0<x)
    (hn : v<n) (he : 5*(2*(r*(s*(t*x))))≤6*v) (hl : SmallLane r s t k m) :
    Q 2 (s*(t*x))*Q 2 (r*(t*x))*Q 2 (r*(s*x))*a (r*(s*x))≤a v := by
  obtain ⟨hk,hm,ho,ho',h₁,h₂,h₃⟩ := hl
  have ha := Nat.mul_pos (by omega : 0<t) hx
  have hv := Nat.lt_of_lt_of_le (by omega : 1<r) (Nat.le_mul_of_pos_right _ ha)
  have hw := Nat.lt_of_lt_of_le (by omega : 1<s) (Nat.le_mul_of_pos_right _ ha)
  have h₄ : 2*(r*(s*x))≤k*(r*(t*x)) := by
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : 2*(r*(s*x))=2*s*(r*x)))
      (Nat.le_trans (Nat.mul_le_mul_right _ h₁) (Nat.le_of_eq (by ac_rfl)))
  have h₅ : 2*(k*(r*(t*x)))≤m*(s*(t*x)) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (t*x) h₂
  have h₆ := Nat.mul_le_mul_right (s*(t*x)) h₃
  rw [Nat.mul_assoc,Nat.mul_assoc 5] at h₆
  have h₇ := h.scale twoPrime hv hk (.inr ho) (by omega)
  have h₈ := h.scale twoPrime hw hm (.inr ho') (by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc,quot]
  have hi := Nat.mul_le_mul h₇ (term_mono h₄)
  rw [quot] at hi
  have hj := Nat.mul_le_mul h₈ (Nat.le_trans hi (term_mono h₅))
  rw [quot] at hj
  exact Nat.le_trans hj (term_mono (by omega))

theorem Prior.small_lane_start (h : Prior n) (hr : 3≤r) (hs : 3≤s) (ht : 1<t) (hx : 0<x)
    (hn : v<n) (he : 5*(2*(r*(s*(t*x))))≤6*v) (hl : SmallLane r s t k m)
    (hw : 2869≤2*(r*(s*(t*x)))) (hh : t<s ∨ t<r) :
    Q 2 (s*(t*x))*Q 2 (r*(t*x))*Q 2 (r*(s*x))*(2*(r*(s*(t*x))))≤a v := by
  have hz := Nat.mul_le_mul_left r (Nat.mul_le_mul_left s (Nat.le_mul_of_pos_left x
    (by omega : 0<t)))
  have hu := h.small_start hr hs hx hh hw (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ hu) (h.small_lane hr hs ht hx hn he hl)

theorem small_lane_odd (hr : 3≤r) (hi : r<s) (hl : 2*r≤s ∨ 11≤r)
    (ht : 11≤t) : ∃ k m, SmallLane t r s k m := by
  by_cases hh : 2*r≤s
  · by_cases hv : t=11
    · exact ⟨1,9,by unfold SmallLane;omega⟩
    obtain ⟨m,hm,ho,ha,hb⟩ := interp_odd_near (by omega : 0<r)
      (by omega : 0<2*t)
    have hz := Nat.mul_le_mul_right t hr
    have hu := Nat.mul_le_mul_right r (by omega : 12≤t)
    rw [Nat.mul_comm t r] at hu
    have hw : 6*m≤5*t := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0<r)
      rw [Nat.mul_assoc,Nat.mul_assoc 5,Nat.mul_comm t r]
      omega
    exact ⟨1,m,by unfold SmallLane;omega⟩
  obtain ⟨m,hm,ho,ha,hb⟩ := interp_odd_near (by omega : 0<r)
    (by omega : 0<6*t)
  have hz := Nat.mul_le_mul_right t (by omega : 11≤r)
  have hu := Nat.mul_le_mul_right r (by omega : 11≤t)
  rw [Nat.mul_comm t r] at hu
  have hw : 6*m≤5*t := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<r)
    rw [Nat.mul_assoc,Nat.mul_assoc 5,Nat.mul_comm t r]
    omega
  exact ⟨3,m,by unfold SmallLane;omega⟩

theorem small_lane_seven (hs : 11≤s) (ht : 13≤t) : ∃ k, SmallLane 7 t s k 5 := by
  obtain ⟨k,hk,ho,ha,hb⟩ := interp_odd_near (by omega : 0<s)
    (by omega : 0<2*t)
  have hz := Nat.mul_le_mul_right t hs
  have hu := Nat.mul_le_mul_right s ht
  rw [Nat.mul_comm t s] at hu
  have hw : 2*k*7≤5*t := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<s)
    rw [Nat.mul_comm _ 7,Nat.mul_assoc,Nat.mul_assoc 2,Nat.mul_assoc 5,Nat.mul_comm t s]
    omega
  exact ⟨k,by unfold SmallLane;omega⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.small_lane
#print axioms A211384Rounding.Prior.small_lane_start
#print axioms A211384Rounding.small_lane_odd
#print axioms A211384Rounding.small_lane_seven
