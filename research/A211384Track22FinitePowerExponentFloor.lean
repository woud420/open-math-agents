import A211384Track22FinitePowerGroups

/-!
# The excess exponent at a unit step

If d divides p-1 for each prime factor p, then a(d) divides
r^excess - 1. For a least counterexample with every prime
aligned, the excess cannot vanish except at a prime square.
-/

namespace A211384Rounding.PowerLoss

variable {n p q t r s x y z d k u v b e f g : ℕ}

theorem common_mass (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hc : ∀ p, p.Prime → p ∣ n → d ∣ p-1)
    (hd : x ∣ n) : 1 ≡ x [MOD d] ∧ 1 ≡ r^(mass r x) [MOD a d] := by
  induction x using Nat.recOnMul with
  | zero => simp [hn.ne'] at hd
  | one => simp [mass,Nat.ModEq]
  | prime p hp =>
    rw [mass_prime _ hp,← ExactFactors.weight_eq hr hs hd]
    have hu := hc p hp hd
    refine ⟨(Nat.modEq_iff_dvd' hp.one_lt.le).mpr hu,?_⟩
    rw [prime_step (prime_iff.mpr hp) (odd_factor ho hp hd)]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [Nat.add_sub_cancel];exact divides hu)
  | mul i j hi hj =>
    have ha := Nat.pos_of_dvd_of_pos hd hn
    obtain ⟨hu,hv⟩ := hi (Nat.dvd_trans (Nat.dvd_mul_right ..) hd)
    obtain ⟨hu',hv'⟩ := hj (Nat.dvd_trans (Nat.dvd_mul_left ..) hd)
    rw [mass_mul r (Nat.pos_of_mul_pos_right ha) (Nat.pos_of_mul_pos_left ha),pow_add]
    exact ⟨by simpa using hu.mul hu',by simpa using hv.mul hv'⟩

theorem common_excess (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hc : ∀ p, p.Prime → p ∣ n → d ∣ p-1)
    (hu : a n = a (n-1)+1) : a d ∣ r^(excess r n)-1 := by
  obtain ⟨hd,ha⟩ := common_mass hn ho hr hs hc (dvd_refl _)
  have hb := divides ((Nat.modEq_iff_dvd' hn).mp hd)
  have ht : 1 ≡ a n [MOD a d] := by
    rw [hu]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [Nat.add_sub_cancel];exact hb)
  have h₁ := mass_le hn ho hr hs (dvd_refl _)
  have h₂ := ha.mul_right (r^(excess r n))
  rw [Nat.one_mul,← pow_add,excess,Nat.add_sub_of_le h₁,← ExactFactors.weight_eq hr hs
    (dvd_refl _)] at h₂
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hr.pos)).mp (ht.trans h₂.symm)

theorem positive_excess (hn : 1 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hu : a n = a (n-1)+1) (hc : ¬n.Prime)
    (hl : ∀ p, p.Prime → p ∣ n → p-1 ∣ n-1)
    (he : ¬Earlier n) (hk : ∀ p, p.Prime → n ≠ p^2) :
    0 < excess r n := by
  have hn₀ : 0 < n := by omega
  by_contra! hh
  have ha := excess_zero hn₀ ho hr hs (by omega)
  have hf : ExactFactors n := ⟨hn₀,ho,hu,hl,ha.mul⟩
  obtain ⟨p,hp,hpn,_⟩ := hf.classification he hr hs hn hc
  exact hk p hp hpn

theorem excess_floor (hn : 1 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hu : a n = a (n-1)+1) (hc : ¬n.Prime)
    (hl : ∀ p, p.Prime → p ∣ n → p-1 ∣ n-1)
    (he : ¬Earlier n) (hk : ∀ p, p.Prime → n ≠ p^2)
    (hd : ∀ p, p.Prime → p ∣ n → d ∣ p-1) :
    (a d + 1)*r^(mass r n) ≤ a n := by
  have hx := positive_excess hn ho hr hs hu hc hl he hk
  have hn₀ := Nat.zero_lt_of_lt hn
  have ha := common_excess hn₀ ho hr hs hd hu
  have hb := one_lt_pow₀ hr.one_lt hx.ne'
  have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hb) ha
  have ht := mass_le hn₀ ho hr hs (dvd_refl _)
  have hv := Nat.mul_le_mul_right (r^(mass r n)) (by omega : a d+1 ≤ r^(excess r n))
  rwa [← pow_add,excess,Nat.sub_add_cancel ht,← ExactFactors.weight_eq hr hs (dvd_refl _)] at hv

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.common_excess
#print axioms A211384Rounding.PowerLoss.excess_floor
