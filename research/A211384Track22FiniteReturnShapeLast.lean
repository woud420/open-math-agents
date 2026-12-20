import A211384Track22FiniteReturnShapeRange

/-!
# Interpolating at three times the deletion immediately below the double
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_last_index (hp : IsPrime p) (hr : IsPrime r) (hl : 5≤p)
    (he : r+1=2*p) (hs : 3*p+2≤s) :
    ∃ u, 0<u ∧ p*r≤u*s ∧ 3*u<r := by
  have h₁ : ¬3∣p := by intro hd;have := hp.factors 3 hd;omega
  have h₂ : ¬3∣r := by intro hd;have := hr.factors 3 hd;omega
  obtain ⟨k,hk⟩ : ∃ k,p=3*k+1 := ⟨p/3,by omega⟩
  refine ⟨2*k,by omega,le_trans ?_ (Nat.mul_le_mul_left _ hs),by omega⟩
  rw [hk,show r=6*k+1 by omega]
  nlinarith

theorem Prior.return_last_rise (h : Prior n) (hp : IsPrime p) (h₁ : 5≤p)
    (hr : r∈z.primeFactors) (he : r+1=2*p) (hs : 3*p+2≤s)
    (hz : 4*(p*p)≤z) (hn : z≤n) :
    Q p (z/r)*Q p (z/s)*a (z/(p-1)+1)*a (z/s)≤a (z-1)^2 := by
  obtain ⟨hr',hr₀,_⟩ := Nat.mem_primeFactors.mp hr
  have hy := Nat.mul_div_cancel' hr₀
  have hv := (tie_mass_div hr).1
  have hw := Nat.mul_lt_mul_of_pos_right (by omega : p<r) hv
  rw [hy] at hw
  obtain ⟨u,hu,hv',hu'⟩ := return_last_index hp (prime_iff.mpr hr') h₁ he hs
  have hi : 1<z/r := (Nat.lt_div_iff_mul_lt' hr₀ 1).mpr (by
    have := Nat.le_mul_of_pos_left p (by omega : 0<p)
    omega)
  have ha : z/(p-1)+1≤3*(z/r) := by
    have hm := Nat.mul_lt_mul_of_pos_right (by omega : r<3*(p-1)) hv
    rw [hy,Nat.mul_right_comm] at hm
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<p-1)).mpr hm
  have hb : p*(z/s)≤u*(z/r) := by
    apply Nat.le_of_mul_le_mul_left _ hr'.pos
    rw [←Nat.mul_assoc,Nat.mul_comm _ p,Nat.mul_left_comm _ u,hy]
    apply le_trans (Nat.mul_le_mul_right _ hv')
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have hc := Nat.mul_lt_mul_of_pos_right hu' hv
  rw [hy,Nat.mul_assoc] at hc
  have hy' := h.product (by decide : 0<3) hu hi (.inl (by decide)) (lt_of_lt_of_le hc hn)
  have hj := le_trans (Nat.mul_le_mul (term_mono ha) (term_mono hb))
    (le_trans hy' (Nat.mul_le_mul_right _ (term_mono (Nat.le_sub_one_of_lt hc))))
  rw [Nat.mul_right_comm (Q p ..*_) (a ..),Nat.mul_assoc (Q p ..) (Q p ..),quot,Nat.mul_assoc]
  rw [Nat.pow_two]
  exact le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.le_of_eq (Nat.mul_comm ..)) hj))
    (by rw [Nat.mul_left_comm,quot];exact Nat.mul_le_mul_left _ (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.return_last_index
#print axioms A211384Rounding.Prior.return_last_rise
