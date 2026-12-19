import A211384Track22FiniteEndSmallSpan

/-!
# Allowing a shift at the first of the three deletions
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.small_initial_shift (h : Prior n) (hr : 3≤r) (hs : 3≤s) (ht : 1<t)
    (hx : 0<x) (hn : v<n) (he : 5*(2*(r*(s*(t*x))))≤6*v)
    {j : Nat} (hj : 0<j) (ho : ¬2∣j) (hj' : 2*(j*s)≤k*t)
    (hl : SmallLane r s t k m) :
    Q 2 (s*(t*x))*Q 2 (r*(t*x))*Q 2 (r*(s*x))*a (j*(r*(s*x)))≤a v := by
  obtain ⟨hk,hm,ho',ho'',_,h₂,h₃⟩ := hl
  have ha := Nat.mul_pos (by omega : 0<t) hx
  have hv := Nat.lt_of_lt_of_le (by omega : 1<r) (Nat.le_mul_of_pos_right _ ha)
  have hw := Nat.lt_of_lt_of_le (by omega : 1<s) (Nat.le_mul_of_pos_right _ ha)
  have hy := Nat.lt_of_lt_of_le (by omega : 1<r) (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by omega : 0<s) hx))
  have h₄ : 2*(j*(r*(s*x)))≤k*(r*(t*x)) := by
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : 2*(j*(r*(s*x)))=2*(j*s)*(r*x)))
      (Nat.le_trans (Nat.mul_le_mul_right _ hj') (Nat.le_of_eq (by ac_rfl)))
  have h₅ : 2*(k*(r*(t*x)))≤m*(s*(t*x)) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (t*x) h₂
  have h₆ := Nat.mul_le_mul_right (s*(t*x)) h₃
  rw [Nat.mul_assoc,Nat.mul_assoc 5] at h₆
  have h₇ := h.scale twoPrime hv hk (.inr ho') (by omega)
  have h₈ := h.scale twoPrime hw hm (.inr ho'') (by omega)
  have h₉ := Nat.mul_le_mul_right (a (j*(r*(s*x))))
    (h.scale twoPrime hy hj (.inr ho) (by omega))
  rw [quot] at h₉
  rw [Nat.mul_assoc,Nat.mul_assoc]
  have hi := Nat.mul_le_mul h₇ (Nat.le_trans h₉ (term_mono h₄))
  rw [quot] at hi
  have hh := Nat.mul_le_mul h₈ (Nat.le_trans hi (term_mono h₅))
  rw [quot] at hh
  exact Nat.le_trans hh (term_mono (by omega))

theorem Prior.small_five_seven (h : Prior n) (ht : 11≤t) (hx : 0<x)
    (he : 5*(2*(5*(7*(t*x))))≤6*v) (hn : v<n) (hw : 2869≤2*(5*(7*(t*x)))) :
    Q 2 (7*(t*x))*Q 2 (5*(t*x))*Q 2 (5*(7*x))*(2*(5*(7*(t*x))))≤a v := by
  let j := (t-10)/20*2+1
  have hj : 0<j ∧ ¬2∣j ∧ 10*j≤t ∧ t≤30*j := by unfold j;omega
  have ha := h.small_initial_shift (by decide : 3≤7) (by decide : 3≤5) (by omega : 1<t) hx
    hn (by omega) hj.1 hj.2.1 (by omega : 2*(j*5)≤1*t)
    (by unfold SmallLane;omega : SmallLane 7 5 t 1 3)
  have hb := Nat.mul_le_mul_right x hj.2.2.1
  have hc := Nat.mul_le_mul_right x hj.2.2.2
  rw [Nat.mul_assoc] at hb
  rw [Nat.mul_assoc] at hc
  have hi : 2≤j*x := by
    by_cases hl : j=1
    · have hg : 2≤x := by
        by_cases ho : x=1
        · rw [ho,Nat.mul_one] at hw
          omega
        omega
      exact Nat.le_trans hg (Nat.le_mul_of_pos_left _ hj.1)
    have := Nat.le_mul_of_pos_right j hx
    omega
  have hz := h.small_square (by omega : 58≤35*(j*x)) (by omega)
  have h₁ := Nat.mul_le_mul_right (35*(j*x)) (by omega : 60≤35*(j*x))
  rw [Nat.mul_comm (Q 2 (7*(t*x))),show 5*(7*x)=7*(5*x) by omega]
  rw [show j*(7*(5*x))=35*(j*x) by ac_rfl] at ha
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : 2*(5*(7*(t*x)))≤a (35*(j*x)))) ha

end A211384Rounding
#print axioms A211384Rounding.Prior.small_initial_shift
#print axioms A211384Rounding.Prior.small_five_seven
