import A211384Track22FinitePowerLoss

/-!
# Detecting and recovering the missing factor

In the prime-power case, a pair of consecutive terms at a prime, or
one term whose index divides the predecessor, gives a product test.
-/

namespace A211384Rounding.PowerLoss

variable {x d r s i j t u w k n p : ℕ}

theorem factor_powers (hr : r.Prime) (hs : a (x*d) = r^s) :
    (∃ u, a x = r^u) ∧ (∃ t, a d = r^t) := by
  have hv := divides (Nat.dvd_mul_right x d)
  have hw := divides (Nat.dvd_mul_left d x)
  rw [hs] at hv hw
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow hr).mp hv
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp hw
  exact ⟨⟨u,hu⟩,⟨t,ht⟩⟩

theorem loss_of_not_dvd (hr : r.Prime) (hs : a (x*d) = r^s)
    (hf : ¬ a x * a d ∣ a (x*d)) : r * a (x*d) ≤ a x * a d := by
  obtain ⟨⟨u,hu⟩,⟨t,ht⟩⟩ := factor_powers hr hs
  rw [hu,ht,← pow_add,hs] at hf ⊢
  rw [← pow_succ']
  apply Nat.pow_le_pow_right hr.pos
  exact Nat.lt_of_not_ge (fun h => hf (Nat.pow_dvd_pow _ h))

theorem force_base (hx : 0 < x) (hi : 0 < i) (hid : i < d)
    (hr : r.Prime) (hs : a (x*d) = r^s)
    (hf : ¬ a x * a d ∣ a (x*d)) (h : a d ≤ r * a i) : r ∣ a i := by
  obtain ⟨u,hu⟩ := (factor_powers hr hs).1
  have hq := loss_of_not_dvd hr hs hf
  have hc := tail_dvd (j := 0) hx hi hid hr hu (by simpa using hq) h
  rw [pow_one] at hc
  exact Nat.dvd_trans hc (Nat.gcd_dvd_right ..)

theorem prime_test (hx : 0 < x) (hp : 3 ≤ p) (hpp : p.Prime) (hpd : p < d)
    (hr : r.Prime) (hs : a (x*d) = r^s) (h : a d ≤ r * a (p-1)) :
    a x * a d ∣ a (x*d) := by
  by_contra hf
  have h₁ := force_base hx (by omega : 0 < p-1) (by omega) hr hs hf h
  have h₂ := force_base hx (by omega) hpd hr hs hf
    (h.trans (Nat.mul_le_mul_left _ (term_mono (Nat.sub_le ..))))
  rw [prime_step (prime_iff.mpr hpp) hp] at h₂
  exact hr.not_dvd_one ((Nat.dvd_add_iff_right h₁).mpr h₂)

theorem shift_test (hx : 0 < x) (hi : 0 < i) (hid : i < d)
    (hr : r.Prime) (hs : a (x*d) = r^s)
    (h : a d ≤ r * a i) (hdv : x*d ∣ n) (hiv : i ∣ n-1)
    (hn : a n = a (n-1)+1) : a x * a d ∣ a (x*d) := by
  by_contra hf
  have hc := force_base hx hi hid hr hs hf h
  have h₁ := Nat.dvd_trans hc (divides hiv)
  have hxd : 1 < x*d := by
    have := Nat.mul_le_mul_right d hx
    rw [Nat.one_mul] at this
    omega
  have hbig := above hxd
  have hne : s ≠ 0 := by
    intro he
    rw [he,pow_zero] at hs
    omega
  have h₂ := Nat.dvd_trans (show r ∣ a (x*d) by rw [hs]; exact dvd_pow_self r hne)
    (divides hdv)
  rw [hn] at h₂
  exact hr.not_dvd_one ((Nat.dvd_add_iff_right h₁).mpr h₂)

theorem aligned_test (hx : 0 < x) (hd : 3 ≤ d)
    (hr : r.Prime) (hs : a (x*d) = r^s)
    (hdv : x*d ∣ n) (hiv : d-1 ∣ n-1) (hn : a n = a (n-1)+1) :
    a x * a d ∣ a (x*d) := by
  obtain ⟨t,ht⟩ := (factor_powers hr hs).2
  exact shift_test hx (by omega) (by omega) hr hs
    ((double_prev hd hr ht).trans (Nat.mul_le_mul_right _ hr.two_le)) hdv hiv hn

theorem all_loss (hx : 0 < x) (hi : 0 < i) (hid : i < d)
    (hr : r.Prime) (hk : r^k * a (x*d) = a x * a d) :
    r^k * a i < Nat.gcd (a x) (a i) * a d := by
  have hh := Nat.mul_lt_mul_of_pos_left (crossing hx hi hid)
    (pow_pos hr.pos k)
  rw [Nat.mul_left_comm (r^k) (Nat.gcd ..),hk,Nat.mul_left_comm (r^k) (a x),
    Nat.mul_left_comm (Nat.gcd ..) (a x)] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

/-- At each term with exactly the forced gcd, the mixed multiple is
determined, provided that the term reaches half of the endpoint. -/
theorem exact_cross (hx : 0 < x) (hi : 0 < i) (hid : i < d)
    (hg : Nat.gcd (a x) (a i) = w)
    (hw : w * a (x*d) = a x * a d) (h : a d ≤ 2 * a i) :
    w * a (x*i) = a x * a i := by
  have hl := Nat.lcm_dvd
    (divides (Nat.dvd_mul_right x i)) (divides (Nat.dvd_mul_left i x))
  have hdv := Nat.mul_dvd_mul_left w hl
  have hgl := Nat.gcd_mul_lcm (a x) (a i)
  rw [hg] at hgl
  rw [hgl] at hdv
  have hw0 : 0 < w := hg ▸ Nat.gcd_pos_of_pos_left (a i) (positive hx)
  have hh := Nat.mul_lt_mul_of_pos_left
    (strict_index (Nat.mul_lt_mul_of_pos_left hid hx)) hw0
  rw [hw] at hh
  have hlt := lt_of_lt_of_le hh (Nat.mul_le_mul_left (a x) h)
  rw [Nat.mul_left_comm (a x) 2] at hlt
  have hp := Nat.mul_pos hw0 (positive (Nat.mul_pos hx hi))
  obtain ⟨c,hc⟩ := hdv
  have h₂ : c < 2 := by
    rw [hc, Nat.mul_comm (a x * a i)] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have h₁ : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ hp : 0 < a x * a i * c)
  rw [hc,show c=1 by omega, Nat.mul_one]

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.prime_test
#print axioms A211384Rounding.PowerLoss.aligned_test
#print axioms A211384Rounding.PowerLoss.exact_cross
