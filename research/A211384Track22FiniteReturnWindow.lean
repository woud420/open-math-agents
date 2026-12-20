import A211384Track22FiniteReturnMargin

/-!
# Removing the exceptional factor in the eightfold jump window
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_six (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hp : ReturnRough p z 1)
    (hd : s∣Q p z) (ht : s.primeFactors.card≤1) :
    6*s≤a (z-1) := by
  have hi := h.pair.left.large
  have hj := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt hi) (Nat.zero_lt_of_lt hj))
  by_contra! hl
  obtain ⟨r,hr,hn',hv⟩ := return_attain h.pair.left (by omega)
    (h.step_resets (by omega) (by omega) hs hf).2.1 hd ht (by decide) hl
    (by have := step_base_size (by omega : 26≤z);omega)
  obtain ⟨hm,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hx := (tie_mass_div hr).1
  have he := Nat.mul_div_cancel' hd
  have hx' : 1<z/r := by
    by_contra! ha
    rw [show z/r=1 by omega,Nat.mul_one] at he
    exact hc (he ▸ hm)
  have ha : ¬IsPrime (z/r) := by
    intro hm'
    have hh : Peak p q (r*(z/r)) := by rwa [he]
    exact hh.step_loss (by omega) (prime_iff.mpr hm) hm' (b:=a (z-1)+2) (by omega)
      (by rwa [he]) (by rwa [he])
  have h₂ : z/r≠2 := fun h₂=>ha (by rw [h₂];exact twoPrime)
  have h₃ : z/r≠3 := fun h₃=>ha (by rw [h₃];exact threePrime)
  have hl : 6≤a (z/r) := by
    rw [←show a 4=6 by decide];exact term_mono (by omega)
  have h₄ := h.before.return_charge_single h.pair.left hz hn hc (Finset.mem_erase.mpr ⟨hn',hr⟩)
    (hp r hr hn')
  rw [Nat.mul_comm 6] at hv
  exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left _ hl) h₄) hv

theorem Peak.return_window (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hn : Q p z≠2*Q p (q*z)) (hp : ReturnRough p z k)
    (hu : 3≤b) (hv : 0<c) (ha : a z≤8*((a (z-1)-1)+b))
    (ht : (residual (lossDiv p q z) c).primeFactors.card≤k)
    (hk : (k=1 ∧ b*c+1≤6) ∨ (2≤k ∧ (b*c+1)^2≤a (Nat.sqrt z))) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  apply Nat.not_lt_of_ge ha
  apply h.return_margin hz hs hf hn _ hu
  have hi := h.pair.left.large
  have hj := h.pair.right.large
  have hn' := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt hi) (Nat.zero_lt_of_lt hj))
  have hd := Nat.dvd_trans (residual_dvd (lossDiv p q z) c)
    (residual_dvd (Q p z) (Q p (q*z)))
  have h₁ : (b*c+1)*residual (lossDiv p q z) c≤a (z-1) := by
    rcases hk with ⟨rfl,hl⟩|⟨hk,hl⟩
    · exact le_trans (Nat.mul_le_mul_right _ hl) (h.return_six hz hc hs hf hp hd ht)
    by_contra! hm
    exact Nat.not_lt_of_ge ht (h.before.return_count_simple h.pair.left hz hn' hc
      (h.step_resets (by omega) (by omega) hs hf).2.1 hp hd hm hk hl)
  have hd' := (residual_spec (v:=c) (loss_pos (q:=q) (by omega : 0<p) (by omega : 0<z))).mp
    (Nat.dvd_refl _)
  have hl := loss_pos (q:=q) (by omega : 0<p) (by omega : 0<z)
  have hh := Nat.pos_of_dvd_of_pos (residual_dvd (lossDiv p q z) c) hl
  have he := Nat.mul_le_mul_left b (Nat.le_of_dvd (Nat.mul_pos hh hv) hd')
  rw [Nat.mul_comm _ c,←Nat.mul_assoc] at he
  rw [Nat.succ_mul] at h₁
  omega

theorem Widest.return_window (hw : Widest p q z) (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hi : p≤q) (hu : hasPower (Q p z))
    (hs : (test p q z).oneSided (a (z-1)+2)) (hn : Q p z≠2*Q p (q*z))
    (ha : a z≤8*(a (z-1)+4)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hv := hw.return_power h hz hc hi hu hs hf
  have := Nat.div_le_self (Q p z) (Nat.gcd (Q p z) (Q p (q*z)))
  have := q_pos (p:=p) (z:=z) (by have := h.pair.left.large;omega) (by omega)
  have := h.return_margin hz hs hf hn (b:=5) (by unfold lossDiv residual;omega) (by decide)
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.return_six
#print axioms A211384Rounding.Peak.return_window
#print axioms A211384Rounding.Widest.return_window
