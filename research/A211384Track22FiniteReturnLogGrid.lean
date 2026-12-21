import A211384Track22FiniteReturnLogFinal

/-!
# Mixed powers with two independent denominators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_log_grid (h : Peak 2 q z) (hz : 26≤z)
    (hd : 1<d) (hl : d≤z) (hq : z^4≤q) (hm : 4*2^m*3^t≤z^3) :
    Q 2 d^(m+1)*packCeiling z^t ≤ a q := by
  have hq' := h.pair.right.large
  have hu := Nat.le_mul_of_pos_right (2*q) (by omega : 0<z)
  have ht := Nat.mul_le_mul_right z hm
  rw [←Nat.pow_succ] at ht
  have hx := Nat.pow_pos (by decide : 0<3) (n:=t)
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (Nat.mul_pos hx (by omega : 0<z-1))
  by_cases hh : t=0
  · subst t
    rw [Nat.pow_zero,Nat.mul_one] at ht
    have hv : 2^(m+1)*((1+1)*d)≤q := by
      refine Nat.le_trans ?_ (Nat.le_trans ht hq)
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
    refine Nat.le_trans ?_ (Nat.le_trans ht hq)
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

end A211384Rounding
#print axioms A211384Rounding.Peak.return_log_grid
