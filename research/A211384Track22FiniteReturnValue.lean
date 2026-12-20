import A211384Track22FiniteReturnFourRows

/-!
# Descent at high slots whenever the base term has at most four distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_four_value (h : Prior n) (hz : 1<z) (hn : z≤n) (hv : SmallFour z)
    (he : a z=modulus z) (hd : s∣a z) (hc : s.primeFactors.card≤4)
    (hu : a (z-1)^2<3*s) :
    ∃ w, z=210*w ∧ s∣Q 2 (35*w)*Q 2 (21*w)*Q 2 (15*w)*a (105*w) := by
  have hs : 1<s := by
    obtain ⟨p,q,r,t,hp,_,_,ht,h₁,h₂,h₃⟩ := hv
    have := Nat.le_of_dvd (by omega : 0<z) ht.dvd
    have := hp.prime.large
    have ht := Nat.pow_le_pow_left (term_mono (by omega : 2≤z-1)) 2
    rw [show a 2=3 by decide] at ht
    omega
  obtain ⟨e,hh,hl,hd'⟩ := return_base_lcm (by omega) he hd
  obtain ⟨p,x,l,rfl,hp,hx,ho,hi,hl',hf⟩ := return_base_partition (by omega) hh hd' hs
  obtain ⟨hx',hx''⟩ := small_four_not_prime hp hx hv
  have hj : ∀ i∈l,ReturnOld p x i := hi
  have ht := Nat.mul_pos (fee_pos (Nat.zero_lt_of_lt hp.large) hx
    (fun i hi=>(hj _ hi).removed)) (positive hx)
  obtain ⟨w,rfl,rfl,rfl⟩ := h.return_old_four hp hx' hn hx'' ho hj (by omega)
    (Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ (Nat.le_of_dvd ht hf)))
  rw [fee_cons,fee_cons,fee_cons,fee_nil,Nat.mul_one,←Nat.mul_assoc (Q 2 (35*w))] at hf
  exact ⟨w,by omega,hf⟩

theorem return_small_value (hz : 0<z) (hh : 210∣z) : 5≤(a z).primeFactors.card := by
  have h₁ : a 6∣a z := divides (Nat.dvd_trans (by decide : 6∣210) hh)
  rw [show a 6=12 by decide] at h₁
  have h₅ : a 35∣a z := divides (Nat.dvd_trans (by decide : 35∣210) hh)
  rw [show a 35=455 by decide +kernel] at h₅
  have hi : 12*455∣a z := (show Nat.Coprime 12 455 by decide).mul_dvd_of_dvd_of_dvd h₁ h₅
  exact le_trans (by decide +kernel : 5≤(Nat.primeFactors (12*455)).card)
    (Finset.card_le_card (Nat.primeFactors_mono hi (positive hz).ne'))

theorem Peak.return_value_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (ht : (a z).primeFactors.card≤4) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  have ha := (h.step_resets (by omega) (by omega) hs hf).1
  have hu := h.modulus_square_high hz hs hf hh
  rw [←ha] at hu
  obtain ⟨w,he,_⟩ := h.before.return_four_value h.base hn (h.high_slot (by omega) hs hf hh).2.1
    ha (Nat.dvd_refl _) ht (by omega)
  have := return_small_value (by omega : 0<z) ⟨w,he⟩
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.return_four_value
#print axioms A211384Rounding.return_small_value
#print axioms A211384Rounding.Peak.return_value_descent
