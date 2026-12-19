import A211384Track22LevelCover

/-!
# Passing a strictly low predecessor through a possible prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem low_composite (hp : 0<p) (hy : 4≤y) (hh : Q p y<b)
    (hb : b≤a y) :
    ∃ i, y-1≤i ∧ i≤y ∧ ¬IsPrime i ∧ Q p i<b := by
  by_cases he : IsPrime y
  · have ht := odd_prime_not_even he (by omega)
    refine ⟨y-1,Nat.le_refl _,by omega,fun hi=>odd_prime_not_even hi (by omega)
      (by omega),Nat.lt_of_not_ge (fun hu=>Nat.not_le_of_lt hh ?_)⟩
    exact unit_carry hp (by omega) (prime_step he (by omega)) hb hu
  exact ⟨y,by omega,Nat.le_refl _,he,hh⟩

theorem multiplier_previous (hz : 3≤z) (hm : 2≤multiplier z) :
    a z≤2*a (z-1) := by
  have hh := Nat.mul_le_mul_right (modulus z) hm
  rw [multiplier_eq (by omega : 0<z)] at hh
  have := step_le hz
  omega

theorem Peak.low_previous (h : Peak p q z) (hz : 3≤z) (hl : p≤q)
    (hd : lossDiv p q z∣multiplier (q*z)) :
    ∃ i, q*z-2≤i ∧ i<q*z ∧ ¬IsPrime i ∧ Q p i<Q p z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hn := Nat.mul_le_mul hq hz
  have ht := Nat.le_of_dvd (mul_pos_of_step (by omega : 0<q*z)) hd
  have := h.big
  have ha := multiplier_previous (by omega : 3≤q*z) (by omega)
  have hh := level_prev (by omega : 0<p) (by omega : 3≤q*z) h.loss hd
  have hv := Nat.le_trans (Nat.mul_le_mul_left (Q p z)
    (by have := above (by omega : 1<z);omega : 2≤a z))
    (by rw [quot];exact term_mono (Nat.mul_le_mul_right z hl) :
      Q p z*a z≤a (q*z))
  obtain ⟨i,hi,hu,hc,hb⟩ := low_composite (by omega : 0<p)
    (by omega : 4≤q*z-1) hh (by omega)
  exact ⟨i,by omega,by omega,hc,hb⟩


theorem Peak.composite_prior (h : Peak p q z) (hc : ¬IsPrime z)
    (hl : p≤q) (ho : p≠2 ∨ ¬2∣z) :
    ∃ i, 2*q≤i ∧ i<q*z ∧ ¬IsPrime i ∧ Q p i<Q p z ∧
      (q*z-2≤i ∨ (q∣i ∧ i∣q*z ∧ 2*i≤q*z)) := by
  have hq := h.pair.right.large
  have hz := h.base
  have hz' : 3≤z := by
    have : z≠2 := fun he=>hc (by rw [he];exact twoPrime)
    omega
  rcases h.level_alternative ho with ⟨_,hd⟩|⟨r,x,hr,_,he,hx,hh⟩
  · obtain ⟨i,hi,hu,hc',hv⟩ := h.low_previous hz' hl hd
    have := Nat.mul_le_mul_left q hz'
    exact ⟨i,by omega,hu,hc',hv,.inl hi⟩
  subst z
  have hx' := prime_complement hr hc hz
  have hv := lt_index hx' (by omega : 0<q)
  rw [Nat.mul_comm x q] at hv
  have hi := Nat.mul_le_mul_left q hx'
  have hh' := Nat.mul_le_mul_right (q*x) hr.large
  rw [Nat.mul_left_comm q r]
  exact ⟨q*x,by omega,by omega,fun ht=>by
    rcases ht.factors q (Nat.dvd_mul_right ..) with he|he <;> omega,hh,
    .inr ⟨Nat.dvd_mul_right ..,Nat.dvd_mul_left ..,hh'⟩⟩

end A211384Rounding
#print axioms A211384Rounding.low_composite
#print axioms A211384Rounding.multiplier_previous
#print axioms A211384Rounding.Peak.low_previous
#print axioms A211384Rounding.Peak.composite_prior
