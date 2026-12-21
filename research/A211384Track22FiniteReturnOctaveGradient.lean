import A211384Track22FiniteReturnOctaveCost

/-!
# A mixed growth criterion independent of a fourth power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_log_gradient (h : Peak 2 q z) (hz : 26≤z)
    (hd : 1<d) (hl : d≤z) (hm : 4*2^m*3^t*z≤q) :
    Q 2 d^(m+1)*packCeiling z^t ≤ a q := by
  have hq' := h.pair.right.large
  have hu := Nat.le_mul_of_pos_right (2*q) (by omega : 0<z)
  have ht := hm
  have hx := Nat.pow_pos (by decide : 0<3) (n:=t)
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (Nat.mul_pos hx (by omega : 0<z-1))
  by_cases hh : t=0
  · subst t
    rw [Nat.pow_zero,Nat.mul_one] at ht
    have hv : 2^(m+1)*((1+1)*d)≤q := by
      refine Nat.le_trans ?_ ht
      rw [Nat.pow_succ']
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))
        (Nat.le_of_eq (by ring))
    have hr := h.before.repeat_odd hd (by decide : 0<1) (by decide)
      (by omega : 2^(m+1)*((1+1)*d)≤q+d) (by omega : q<2*q*z)
    rw [Nat.pow_zero]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (positive (by omega : 0<1*d))) hr
  have hc : 3≤3^t := by simpa using Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤t)
  have hw := Nat.mul_le_mul_right z hc
  have hv : 2^(m+1)*((i+1)*d)≤q := by
    refine Nat.le_trans ?_ ht
    rw [Nat.pow_succ',Nat.mul_comm 2 (2^m),Nat.mul_comm 4,Nat.mul_assoc (2^m),
      Nat.mul_assoc (2^m),Nat.mul_assoc (2^m)]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_assoc 4,Nat.add_mul i,Nat.one_mul]
    rw [Nat.mul_sub,Nat.mul_one] at h₂
    omega
  have ht' := Nat.le_mul_of_pos_left ((i+1)*d) (Nat.two_pow_pos (m+1))
  rw [Nat.add_mul,Nat.one_mul] at ht' hv
  have hp := h.before.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<z-1)
    (by decide : 0<1) (by rw [Nat.one_mul];omega : 3^t*(1*(z-1))<2*q*z)
  rw [Nat.one_mul] at hp
  have hr := h.before.repeat_odd hd hi ho (by rw [Nat.add_mul,Nat.one_mul];omega : 2^(m+1)*((i+1)*d)≤q+d) (by omega : q<2*q*z)
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans ?_ (Nat.le_trans hp
    (term_mono h₁)))) hr
  exact Nat.le_trans (Nat.pow_le_pow_left (by have := (return_log_tri hz).1;omega) _)
    (Nat.le_mul_of_pos_right _ (positive (by omega)))

theorem Peak.return_octave_gradient (h : Peak 2 q z) (hz : 26≤z)
    (hd : 1<d) (hl : d≤z) (hm : 0<m)
    (hv : Q z q^m≤Q 2 z^j*packCeiling z^(t*m))
    (he : j≤k*m) (hq : 4*2^k*3^t*z≤q) :
    Q 2 d*Q z q≤a q := by
  have hb : Q z q≤Q 2 z^k*packCeiling z^t := by
    apply Nat.le_of_not_lt
    intro hh
    apply Nat.not_le_of_lt (Nat.pow_lt_pow_left hh hm.ne')
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
    exact Nat.le_trans hv (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (q_pos (by decide) (by omega)) he))
  obtain ⟨i,hi,hu,h₁,h₂⟩ : ∃ i, 1< i ∧ i≤z ∧ Q 2 d≤Q 2 i ∧ Q 2 z≤Q 2 i := by
    rcases Nat.le_total (Q 2 d) (Q 2 z) with hh|hh
    · exact ⟨z,by omega,le_rfl,hh,le_rfl⟩
    exact ⟨d,hd,hl,le_rfl,hh⟩
  apply Nat.le_trans _ (h.return_log_gradient hz hi hu hq)
  rw [Nat.pow_succ',Nat.mul_assoc]
  exact Nat.mul_le_mul h₁ (Nat.le_trans hb (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₂ _)))

end A211384Rounding
#print axioms A211384Rounding.Peak.return_log_gradient
#print axioms A211384Rounding.Peak.return_octave_gradient
