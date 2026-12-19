import A211384Track22FiniteRatioStart

/-!
# Three weighted odd deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.ratio_five_seven (h : Prior n) (ht : 11≤t) (hx : 0<x)
    (he : 5*(2*(5*(7*(t*x))))≤6*v) (hn : v<n) (hw : RatioPay n (2*(5*(7*(t*x)))) b) :
    Q 2 (7*(t*x))*Q 2 (5*(t*x))*Q 2 (5*(7*x))*b≤a v := by
  let j := (t-10)/20*2+1
  have hj : 0<j ∧ ¬2∣j ∧ 10*j≤t ∧ t≤30*j := by unfold j;omega
  have ha := h.small_initial_shift (by decide : 3≤7) (by decide : 3≤5) (by omega : 1<t) hx
    hn (by omega) hj.1 hj.2.1 (by omega : 2*(j*5)≤1*t)
    (by unfold SmallLane;omega : SmallLane 7 5 t 1 3)
  have hb := Nat.mul_le_mul_right x hj.2.2.1
  have hc := Nat.mul_le_mul_right x hj.2.2.2
  rw [Nat.mul_assoc] at hb
  rw [Nat.mul_assoc] at hc
  have hi := Nat.mul_pos hj.1 hx
  have hz := hw.1 (35*(j*x)) (by
    have hf := Nat.mul_le_mul_right (j*x) (Nat.pow_le_pow_left
      (by omega : 70≤2*(35*(j*x))) 2)
    have hg := Nat.mul_le_mul_left ((2*(35*(j*x)))^2)
      (by omega : j*x≤2*(35*(j*x)))
    rw [Nat.pow_succ]
    exact Nat.le_trans (by omega : 2*(5*(7*(t*x)))≤70^2*(j*x)) (Nat.le_trans hf hg)) (by omega)
  rw [Nat.mul_comm (Q 2 (7*(t*x))),show 5*(7*x)=7*(5*x) by omega]
  rw [show j*(7*(5*x))=35*(j*x) by ac_rfl] at ha
  exact Nat.le_trans (Nat.mul_le_mul_left _ hz) ha

theorem Prior.ratio_odd (h : Prior n) (hr : IsPrime r) (hs : IsPrime s) (ht' : IsPrime t)
    (hl : 3≤r) (hi : r<s) (hj : s<t) (ht : 11≤t) (hx : 0<x)
    (he : 5*(2*(r*(s*(t*x))))≤6*v) (hn : v<n) (hw : RatioPay n (2*(r*(s*(t*x)))) b) :
    Q 2 (s*(t*x))*Q 2 (r*(t*x))*Q 2 (r*(s*x))*b≤a v := by
  by_cases hv : 2*r≤s ∨ 11≤r
  · obtain ⟨k,m,hk⟩ := small_lane_odd hl hi hv ht
    have hh := h.ratio_start (by omega : 3≤t) hl (by omega : 1<s) hx hn
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) he) hk
      (hw.mono (by ac_rfl)) (.inr hj)
    simp only [Nat.mul_left_comm t s, Nat.mul_left_comm t r] at hh
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hh
  have hp := lane_small_prime hs (by omega)
  have hq : r=3 ∨ r=5 ∨ r=7 := by
    by_cases hh : r=3
    · exact .inl hh
    have := lane_small_prime hr (by omega)
    omega
  rcases hq with rfl|rfl|rfl
  · have ha : s=5 := by omega
    subst s
    have hb := Nat.le_mul_of_pos_right t hx
    have hu := ratio_fifteen ht hx (by omega) (hw.mono (by omega))
    rw [Nat.mul_assoc,Nat.mul_assoc,show 3*(5*x)=15*x by omega]
    have hv := h.product (by decide : 0<2) (by decide : 0<3)
      (by omega : 1<4*(t*x)) (.inr (by decide)) (by omega)
    have hc := Nat.le_trans (Nat.mul_le_mul
      (term_mono (by omega : 2*(3*(t*x))≤2*(4*(t*x))))
      (term_mono (by omega : 2*(5*(t*x))≤3*(4*(t*x)))))
      (Nat.le_trans hv (Nat.mul_le_mul (term_mono (by omega : 2*(3*(4*(t*x)))≤v))
        (term_mono (by omega : 4*(t*x)≤5*(t*x)))))
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu))
    rw [quot]
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<5*(t*x)))
    rw [Nat.mul_comm (Q ..),Nat.mul_assoc,quot]
    exact hc
  · have ha : s=7 := by omega
    subst s
    exact h.ratio_five_seven ht hx he hn hw
  obtain ⟨k,hk⟩ := small_lane_seven (by omega : 11≤s)
    (by have := lane_small_prime ht' (by omega);omega : 13≤t)
  have hh := h.ratio_start (by decide : 3≤7) (by omega : 3≤t) (by omega : 1<s) hx hn
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) he) hk
    (hw.mono (by ac_rfl)) (.inl hj)
  rw [Nat.mul_left_comm t s] at hh
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hh

end A211384Rounding
#print axioms A211384Rounding.Prior.ratio_five_seven
#print axioms A211384Rounding.Prior.ratio_odd
