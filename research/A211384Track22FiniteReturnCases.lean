import A211384Track22FiniteReturnPrincipal

/-!
# Descent from too few primes in either denominator, with both slot ranges covered
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_low_prime (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (ht : (requirement p q z).primeFactors.card≤1) :
    ∃ r∈z.primeFactors,r<p ∧ a (z-1)<2*spanRisePart p z r := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hv := h.high_slot (by omega) hs hf hh
  have hd := Nat.dvd_trans (need_flip hp hq (by omega : 0<z)) (Nat.gcd_dvd_left ..)
  have hk := corner_slot_limit hp hq (by omega : 0<z)
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt hp) (Nat.zero_lt_of_lt hq))
  obtain ⟨r,hr,hi,hb,hx⟩ := h.before.return_exception h.pair.left hz hn hv.2.1
    (h.step_resets (by omega) (by omega) hs hf).2.1 hd ht (by decide)
    (by omega : a (z-1)<2*requirement p q z) (by decide)
  simp only [ne_eq,not_true_eq_false,and_false,if_false,Nat.pow_one] at hb hx
  exact ⟨r,hr,by omega,hx⟩

theorem Peak.return_low_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (ht : (requirement p q z).primeFactors.card≤1)
    (hp : ∀ r∈z.primeFactors,p≤r) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨r,hr,hl,_⟩ := h.return_low_prime hz hs hf hh ht
  exact Nat.not_lt_of_ge (hp r hr) hl

theorem Peak.return_loss_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hb : 0<b) (hk : 2≤k) (ht : (residual (lossDiv p q z) b).primeFactors.card≤k)
    (hp : ReturnRough p z k)
    (hh : (a z≤8*(a (z-1)-1) ∧ Q p z≠2*Q p (q*z) ∧
       (4*b)^2≤a (Nat.sqrt z)) ∨ (a (z-1)<2*(slots p q z+1) ∧
       (2*multiplier (p*q*z)*b)^2≤a (Nat.sqrt z))) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hi := h.pair.left.large
  have hj := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt hi) (Nat.zero_lt_of_lt hj))
  have hd := Nat.dvd_trans (residual_dvd (lossDiv p q z) b)
    (residual_dvd (Q p z) (Q p (q*z)))
  have hh' {c : Nat} := h.before.return_count_simple (c:=c) h.pair.left hz hn hc
    (h.step_resets (by omega) (by omega) hs hf).2.1 hp hd
  have hd' := (residual_spec (v:=b) (loss_pos (q:=q) (by omega : 0<p) (by omega : 0<z))).mp
    (Nat.dvd_refl _)
  have hy := step_base_size (by omega : 26≤z)
  have hv := loss_pos (q:=q) (by omega : 0<p) (by omega : 0<z)
  have hv' := Nat.pos_of_dvd_of_pos (residual_dvd (lossDiv p q z) b) hv
  have hl := Nat.le_of_dvd (Nat.mul_pos hv' hb) hd'
  rcases hh with ⟨hu,he,hr⟩|⟨hu,hr⟩
  · have hm := ((h.near_half hz hs hf).resolve_right (Nat.not_lt_of_ge hu)).price
      (b:=3) (by omega) he
    rw [Nat.mul_comm _ b] at hl
    exact Nat.not_lt_of_ge ht (hh' (by rw [Nat.mul_assoc];omega) hk hr)
  have h₁ := corner_slot_limit hi hj (by omega : 0<z)
  have h₂ := requirement_pos (by omega : 0<p) (by omega : 0<q) (by omega : 0<z)
  have h₃ := (residual_spec (v:=multiplier (p*q*z)) h₂).mp (Nat.dvd_refl _)
  rw [←need_greedy (by omega) (by omega) (by omega)] at h₃
  have h₄ := Nat.le_of_dvd (Nat.mul_pos hv (mul_pos_of_step (Nat.mul_pos
    (Nat.mul_pos (by omega) (by omega)) (by omega)))) h₃
  apply Nat.not_lt_of_ge ht
  apply hh' _ hk hr
  rw [show 2*multiplier (p*q*z)*b*residual (lossDiv p q z) b=
      2*(residual (lossDiv p q z) b*b*multiplier (p*q*z)) by ac_rfl]
  have := Nat.mul_le_mul_right (multiplier (p*q*z)) hl
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.return_low_prime
#print axioms A211384Rounding.Peak.return_low_descent
#print axioms A211384Rounding.Peak.return_loss_descent
