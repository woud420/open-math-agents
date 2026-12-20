import A211384Track22FiniteReturnWeight

/-!
# A prime count for every large divisor of a reset quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_weighted (h : Prior n) (hp : IsPrime p) (hz : 27≤z) (hn : z≤n)
    (hc : ¬Nat.Prime z) (ha : a (p*z)=modulus (p*z)) (ht : ReturnRough p z k)
    (hd : s∣Q p z) (hb : s.primeFactors.card≤b) :
    s^k*a (Nat.sqrt z)^(b-1)≤a (z-1)^b := by
  obtain ⟨e,he,hl,hd'⟩ := return_support hp (by omega) ha hd
  have hu := Nat.zero_lt_of_lt hp.large
  have hw : e⊆z.primeFactors := Finset.Subset.trans he (Finset.erase_subset _ _)
  have h₁ := Nat.le_of_dvd (Finset.prod_pos fun r hr=>Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos hu (tie_mass_div (hw hr)).1))) hd'
  have h₂ := Nat.mul_le_mul (Nat.pow_le_pow_left h₁ k) (return_weight (by omega) hw)
  have hv : s^k*a (Nat.sqrt z)^(e.card-1)≤a (z-1)^e.card := by
    rw [←Finset.prod_pow,←Finset.prod_mul_distrib] at h₂
    rw [←Finset.prod_const]
    exact le_trans h₂ (Finset.prod_le_prod' fun _ hi=>h.return_charge hp hz hn hc (he hi) ht)
  have h₃ := Nat.mul_le_mul hv (Nat.pow_le_pow_left
    (term_mono (show Nat.sqrt z≤z-1 by have := Nat.sqrt_lt_self (by omega : 1<z);omega)) (b-e.card))
  have hl' := le_trans hl hb
  rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,Nat.add_sub_of_le hl'] at h₃
  apply le_trans _ h₃
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (positive (Nat.sqrt_pos.mpr (by omega))) (by omega))

theorem Prior.return_count (h : Prior n) (hp : IsPrime p) (hz : 27≤z) (hn : z≤n)
    (hc : ¬Nat.Prime z) (ha : a (p*z)=modulus (p*z)) (ht : ReturnRough p z k)
    (hd : s∣Q p z) (hl : a (z-1)^u<c*s)
    (hk : 0<k) (hr : c^k≤a (Nat.sqrt z)^(u*k-1)) :
    u*k<s.primeFactors.card := by
  by_contra! hb
  have hv := h.return_weighted hp hz hn hc ha ht hd hb
  have hw := Nat.pow_lt_pow_left hl hk.ne'
  rw [←Nat.pow_mul,Nat.mul_pow,Nat.mul_comm (c^k)] at hw
  exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left _ hr) hv) hw

theorem Prior.return_count_simple (h : Prior n) (hp : IsPrime p) (hz : 27≤z) (hn : z≤n)
    (hc : ¬Nat.Prime z) (ha : a (p*z)=modulus (p*z)) (ht : ReturnRough p z k)
    (hd : s∣Q p z) (hl : a (z-1)<c*s) (hk : 2≤k) (hr : c^2≤a (Nat.sqrt z)) :
    k<s.primeFactors.card := by
  have hv : 0<c := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hl)
  have hm := Nat.pow_le_pow_left hr (k-1)
  rw [←Nat.pow_mul] at hm
  have := h.return_count hp hz hn hc ha ht hd (u:=1) (by rw [Nat.pow_one];exact hl)
    (by omega) (by rw [Nat.one_mul];exact le_trans (Nat.pow_le_pow_right hv (by omega)) hm)
  rwa [Nat.one_mul] at this

end A211384Rounding
#print axioms A211384Rounding.Prior.return_weighted
#print axioms A211384Rounding.Prior.return_count
#print axioms A211384Rounding.Prior.return_count_simple
