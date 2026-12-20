import A211384Track22FiniteReturnShapeIndices

/-!
# Separating two prime deletions on opposite sides of twice the multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_rise_general (h : Prior n) (hp : IsPrime p) (h₁ : 5≤p)
    (hr : r∈z.primeFactors) (ht : p<r)
    (hs : 2*p<s) (hz : 4*(p*p)≤z) (hn : z≤n)
    (he₀ : r+3<2*p ∨ r+3=2*p ∧ 2*p+3≤s) :
    Q p (z/r)*Q p (z/s)*a (z/(p-1)+1)*a (z/s)≤a (z-1)^2 := by
  have hy := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1
  have hv := (tie_mass_div hr).1
  have hw := Nat.mul_lt_mul_of_pos_right ht hv
  rw [hy] at hw
  have ho : ¬2∣p := odd_prime_not_even hp (by omega)
  have he : ¬2∣(p-2) := by omega
  have h₀ : ∃ i, 1< i ∧ z/(p-1)+1≤2*i ∧ 2*((p-2)*i)<z ∧
      p*(z/s)≤(p-2)*i ∧ i≤z/r := by
    rcases he₀ with h₀|⟨h₀,h₂⟩
    · obtain ⟨ha,hb,hc,hd,ht⟩ := return_shape_indices h₁ hz hs
        (Nat.mem_primeFactors.mp hr).2.1
      exact ⟨_,ha,hb,hc,hd,ht (by omega)⟩
    obtain ⟨ha,hb,hc,hd⟩ := return_scale_indices h₁ hz h₂
    have h₃ := Nat.mul_le_mul_left (p-2) (Nat.div_le_self z (2*p-3))
    let i := z/(2*p-3)
    have hr' : r=2*p-3 := by omega
    refine ⟨i,?_,?_,?_,?_,le_of_eq (by rw [hr'])⟩
    · have := Nat.le_mul_of_pos_left p (by omega : 0<p)
      exact (Nat.le_div_iff_mul_le (by omega : 0<2*p-3)).mpr (by omega)
    · rw [hr'] at hy
      have hu : z=(2*p-3)*i := hy.symm
      have ht' : 2*i*(p-1)=z+i := by
        rw [Nat.mul_right_comm,show 2*(p-1)=2*p-3+1 by omega,Nat.succ_mul,←hu]
      have hm : 0< i := by unfold i;rw [←hr'];exact hv
      exact (Nat.div_lt_iff_lt_mul (by omega : 0<p-1)).mpr (by omega)
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))) hc
    · have hh : p*(2*p-3)≤(p-2)*s := by
        apply le_trans _ (Nat.mul_le_mul_left _ h₂)
        obtain ⟨w,hw'⟩ := Nat.exists_eq_add_of_le h₁
        rw [hw',show 5+w-2=3+w by omega,show 2*(5+w)-3=7+2*w by omega]
        nlinarith
      apply Nat.le_of_mul_le_mul_left _ (show 0<2*p-3 by omega)
      rw [←Nat.mul_assoc,Nat.mul_comm _ p,Nat.mul_left_comm _ (p-2)]
      apply le_trans (Nat.mul_le_mul_right _ hh)
      rw [Nat.mul_assoc,show (2*p-3)*i=z by rw [hr'] at hy;exact hy]
      exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  obtain ⟨i,ha,hb,hc,hd,hi⟩ := h₀
  have hx : Q p (z/r)*a i≤a (z-1) := le_trans (Nat.mul_le_mul_left _ (term_mono hi))
    (by rw [quot];exact term_mono (by omega))
  have hy' := h.product (by decide : 0<2) (by omega : 0<p-2) ha (.inr he) (lt_of_lt_of_le hc hn)
  have hj := le_trans (Nat.mul_le_mul (term_mono hb) (term_mono hd))
    (le_trans hy' (Nat.mul_le_mul_right _ (term_mono (Nat.le_sub_one_of_lt hc))))
  rw [Nat.mul_right_comm (Q p ..*_) (a ..),Nat.mul_assoc (Q p ..) (Q p ..),quot,Nat.mul_assoc]
  rw [Nat.pow_two]
  exact le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.le_of_eq (Nat.mul_comm ..)) hj))
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ hx)

end A211384Rounding
#print axioms A211384Rounding.Prior.return_rise_general
