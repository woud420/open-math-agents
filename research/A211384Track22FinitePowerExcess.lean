import A211384Track22FinitePowerUnaligned

/-!
# Comparing with the total weight for every prime-power term

The excess at x is log_r a(x) minus the sum of the weights of
the prime factors of x, counted with multiplicity. It is nonnegative
and nondecreasing along the divisors of n.
-/

namespace A211384Rounding.PowerLoss

variable {n p q r s x y z k u v b : ℕ} {L : List ℕ}

def mass (r n : ℕ) := (n.primeFactorsList.map (ExactFactors.weight r)).sum

def excess (r n : ℕ) := ExactFactors.weight r n - mass r n

theorem mass_mul (r : ℕ) (hx : 0 < x) (hy : 0 < y) :
    mass r (x*y) = mass r x + mass r y := by
  unfold mass
  have h := (Nat.perm_primeFactorsList_mul hx.ne' hy.ne').map (ExactFactors.weight r)
  rw [h.sum_eq,List.map_append,List.sum_append]

theorem mass_prime (r : ℕ) (hp : p.Prime) : mass r p = ExactFactors.weight r p := by
  simp [mass,Nat.primeFactorsList_prime hp]

theorem weight_step (h : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hd : x*p ∣ n) :
    ExactFactors.weight r x + ExactFactors.weight r p ≤ ExactFactors.weight r (x*p) := by
  have hx := Nat.dvd_trans (Nat.dvd_mul_right ..) hd
  have hi := Nat.dvd_trans (Nat.dvd_mul_left ..) hd
  have hc := divides hx
  rw [hs] at hc
  have ht := single_gain hp (odd_factor ho hp hi) hr (ExactFactors.weight_eq hr hs hi)
    (ExactFactors.weight_pos hr hs hp hi) (Nat.pos_of_dvd_of_pos hx h) hc
  rw [ExactFactors.weight_eq hr hs hx,ExactFactors.weight_eq hr hs hi,
    ExactFactors.weight_eq hr hs hd,← pow_add] at ht
  exact (Nat.pow_le_pow_iff_right hr.one_lt).mp ht

theorem weight_extend (h : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hd : x*y ∣ n) :
    ExactFactors.weight r x + mass r y ≤ ExactFactors.weight r (x*y) := by
  induction y using Nat.recOnMul generalizing x with
  | zero => simp [h.ne'] at hd
  | one => simp [mass]
  | prime p hp => rw [mass_prime r hp];exact weight_step h ho hr hs hp hd
  | mul i j hi hj =>
    have hy := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd h)
    rw [← Nat.mul_assoc] at hd ⊢
    rw [mass_mul r (Nat.pos_of_mul_pos_right hy) (Nat.pos_of_mul_pos_left hy),← Nat.add_assoc]
    exact le_trans (Nat.add_le_add_right
      (hi (Nat.dvd_trans (Nat.dvd_mul_right ..) hd)) _) (hj hd)

theorem mass_le (h : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hd : x ∣ n) : mass r x ≤ ExactFactors.weight r x := by
  have ht := weight_extend h ho hr hs (by rwa [Nat.one_mul] : 1*x ∣ n)
  rw [Nat.one_mul] at ht
  omega

theorem excess_mono (h : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hx : x ∣ y) (hy : y ∣ n) : excess r x ≤ excess r y := by
  obtain ⟨v,hv⟩ := hx
  subst y
  have ht := weight_extend h ho hr hs hy
  have hl := Nat.pos_of_dvd_of_pos hy h
  unfold excess
  rw [mass_mul r (Nat.pos_of_mul_pos_right hl) (Nat.pos_of_mul_pos_left hl)]
  omega

theorem excess_zero (h : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (he : excess r n = 0) : Flat n := by
  have ha : ∀ x, x ∣ n → ExactFactors.weight r x = mass r x := by
    intro x hx
    have h₁ := excess_mono h ho hr hs hx (dvd_refl _)
    have h₂ := mass_le h ho hr hs hx
    unfold excess at h₁ he
    omega
  apply flat_power h ho hr hs
  intro x y hd
  have hl := Nat.pos_of_dvd_of_pos hd h
  have hx := Nat.dvd_trans (Nat.dvd_mul_right ..) hd
  have hy := Nat.dvd_trans (Nat.dvd_mul_left ..) hd
  rw [ExactFactors.weight_eq hr hs hd,ExactFactors.weight_eq hr hs hx,ExactFactors.weight_eq hr hs hy,
    ha _ hd,ha _ hx,ha _ hy,mass_mul r (Nat.pos_of_mul_pos_right hl)
      (Nat.pos_of_mul_pos_left hl),pow_add]

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.excess_mono
#print axioms A211384Rounding.PowerLoss.excess_zero
