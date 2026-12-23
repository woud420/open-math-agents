import A211384Track22RecoverGatePeak

/-!
# Bounding a term when the multipliers on a progression are bounded
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem bounded_mult_cover (hb : ∀ p, 0 < p → multiplier (p*i) ≤ b)
    {D : ℕ} (hx : 0 < x) (hd : ∀ d, d ∣ x → ¬i ∣ d → a d ∣ D) :
    a x ∣ b.factorial^(x.log2+1) * D := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : i ∣ x
    · have hm : multiplier x ∣ b.factorial := by
        obtain ⟨p,rfl⟩ := h
        apply Nat.dvd_factorial (mul_pos_of_step hx)
        rw [Nat.mul_comm]
        exact hb p (Nat.pos_of_mul_pos_left hx)
      rw [Nat.pow_succ',Nat.mul_assoc,←multiplier_eq hx]
      refine Nat.mul_dvd_mul hm ((part_spec ..).mpr ?_)
      intro d hd' hl hn
      have hw := tie_log_drop hd' hl hn
      exact Nat.dvd_trans (ih d hl hd' (fun j hj => hd j (Nat.dvd_trans hj hn)))
        (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow _ hw) D)
    exact Nat.dvd_mul_left_of_dvd (hd _ (dvd_refl _) h) _

theorem proper_power_root (hi : 1 < i) (hk : 0 < k) (hd : d ∣ i^k)
    (hn : ¬i ∣ d) : d ∣ (i.gcd d)^k ∧ i.gcd d ≤ i/2 := by
  have hv := Nat.gcd_dvd_left i d
  have hl : i.gcd d ≠ i := by
    intro h
    exact hn (h ▸ Nat.gcd_dvd_right i d)
  have hp := Nat.gcd_pos_of_pos_left d (by omega : 0 < i)
  constructor
  · rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd hd (dvd_pow_self _ hk.ne')
  have ht := Nat.le_of_dvd (by omega : 0 < i) hv
  obtain ⟨r,hr⟩ := hv
  have hs : 2 ≤ r := by
    by_contra! hh
    interval_cases r <;> simp only [Nat.mul_zero,Nat.mul_one] at hr <;> omega
  have := Nat.mul_le_mul_left (i.gcd d) hs
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.bounded_mult_cover
#print axioms A211384Rounding.LastFall.proper_power_root
