import A211384Track22FinitePowerList

/-!
# A prime multiple of the maximum exponent is impossible

If the sum is b times the leading exponent g with b prime, each
other exponent f divides bg but does not divide g. Removing all
copies of b from g shows that each f contains at least one more
copy of b than g does. Summing the f gives a contradiction.
-/

namespace A211384Rounding.PowerLoss.ExactFactors

variable {n p q t r s e f g b k v : ℕ} {L : List ℕ}

theorem extra_copy (hb : b.Prime) (hd : f ∣ b*g) (hn : ¬f ∣ g)
    (hg : g = b^k*v) : b^(k+1) ∣ f := by
  obtain ⟨m,hm⟩ := hd
  have hb' : ¬b ∣ m := by
    rintro ⟨i,hi⟩
    rw [hi,Nat.mul_left_comm] at hm
    exact hn ⟨i,Nat.eq_of_mul_eq_mul_left hb.pos hm⟩
  have hc := (hb.coprime_iff_not_dvd.mpr hb').pow_left (k+1)
  apply hc.dvd_of_dvd_mul_right
  rw [← hm,hg,← Nat.mul_assoc,← pow_succ']
  exact Nat.dvd_mul_right ..

theorem sum_not_prime_multiple (hg : 0 < g) (he : g + L.sum = s)
    (h : ∀ f ∈ L, f ∣ s ∧ ¬f ∣ g) (hb : b.Prime) : s ≠ b*g := by
  intro hs
  obtain ⟨k,v,hv,hw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hg.ne' b hb.ne_one
  have h₁ : b^(k+1) ∣ L.sum := by
    apply List.dvd_sum
    intro f hf
    obtain ⟨hd,hn⟩ := h f hf
    rw [hs] at hd
    exact extra_copy hb hd hn hw
  have h₂ : b^(k+1) ∣ s := by
    rw [hs,hw,← Nat.mul_assoc,← pow_succ']
    exact Nat.dvd_mul_right ..
  have h₃ := (Nat.dvd_add_iff_left h₁).mpr (he.symm ▸ h₂ : b^(k+1) ∣ g+L.sum)
  rw [hw,pow_succ] at h₃
  exact hv (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hb.pos) h₃)

theorem sum_contradiction (hg : 0 < g) (he : g + L.sum = s)
    (h : ∀ f ∈ L, f ∣ s ∧ ¬f ∣ g) (hd : g ∣ s)
    (hl : g < s) (hu : s < 4*g) : False := by
  obtain ⟨b,hb⟩ := hd
  rw [Nat.mul_comm] at hb
  have h₁ : 1 < b := Nat.lt_of_mul_lt_mul_right (by rw [Nat.one_mul,← hb];exact hl :
    1*g < b*g)
  have h₂ := Nat.lt_of_mul_lt_mul_right (show b*g < 4*g by omega)
  have hp : b.Prime := by
    rcases (show b = 2 ∨ b = 3 by omega) with rfl|rfl <;> decide
  exact sum_not_prime_multiple hg he h hp hb

end A211384Rounding.PowerLoss.ExactFactors

#print axioms A211384Rounding.PowerLoss.ExactFactors.sum_contradiction
