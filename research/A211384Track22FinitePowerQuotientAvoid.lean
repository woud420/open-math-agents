import A211384Track22FinitePowerQuotientOrder

/-!
# A divisor restriction at the intermediate position

The position carries a term of the form r^(s-j) (r^j-1).
If the predecessor of any odd prime divisor t of n divides
the position, the weight of t divides j.
-/

namespace A211384Rounding.PowerLoss

variable {n p q t r s x y b e f g j i : ℕ}

theorem pow_sub_one_reflect (hr : 1 < r) (h : r^g-1 ∣ r^j-1) : g ∣ j := by
  have ht := Nat.gcd_eq_left h
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at ht
  have h₁ := Nat.one_le_pow g r (by omega)
  have h₂ := Nat.one_le_pow (Nat.gcd g j) r (by omega)
  exact Nat.gcd_eq_left_iff_dvd.mp ((Nat.pow_right_inj hr).mp (by omega))

theorem pow_sub_one_cancel (hr : 1 < r) (hg : 0 < g)
    (h : r^g-1 ∣ r^i*(r^j-1)) : g ∣ j := by
  have hc := (Nat.coprime_self_sub_right
    (Nat.one_le_pow g r (by omega))).mpr (Nat.coprime_one_right _)
  have hc' := (hc.of_dvd_left (dvd_pow_self r hg.ne')).pow_left i
  exact pow_sub_one_reflect hr (hc'.symm.dvd_of_dvd_mul_left h)

theorem next_bounds (he : 0 < e) :
    f < e*(f/e+1) ∧ e*(f/e+1) ≤ f+e := by
  refine ⟨Nat.lt_mul_div_succ f he,?_⟩
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le f e) _

theorem block_bounds (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (hl : p < q)
    (hx : n = p*q*x) :
    ExactFactors.weight r q < nextBlock r p q ∧
    nextBlock r p q < 2*ExactFactors.weight r q ∧ nextBlock r p q ≤ s := by
  have hi : p*q ∣ n := ⟨_,hx⟩
  have hdp := Nat.dvd_trans (Nat.dvd_mul_right ..) hi
  have hdq := Nat.dvd_trans (Nat.dvd_mul_left ..) hi
  have ha := strict_index hl
  rw [ExactFactors.weight_eq hr hs hdp,ExactFactors.weight_eq hr hs hdq] at ha
  have hab := (Nat.pow_lt_pow_iff_right hr.one_lt).mp ha
  have hb := weight_step hn ho hr hs hq hi
  have hc := divides hi
  rw [ExactFactors.weight_eq hr hs hi,hs] at hc
  have := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp hc
  obtain ⟨h₁,h₂⟩ := next_bounds (f:=ExactFactors.weight r q)
    (ExactFactors.weight_pos hr hs hp hdp)
  unfold nextBlock
  omega

theorem block_divides (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (hl : p < q)
    (hx : n = p*q*x) (he : excess r n = excess r x) (ht : t.Prime)
    (hd : t ∣ n) (hv : t-1 ∣ n-q%(p-1)*x) :
    ExactFactors.weight r t ∣ nextBlock r p q := by
  have ha := (block_at hn ho hr hs hp hq hl hx he).2
  have hb := (block_bounds hn ho hr hs hp hq hl hx).2.2
  have hc : r^(s-nextBlock r p q)*(r^(nextBlock r p q)-1) =
      a (n-q%(p-1)*x) := by
    rw [Nat.mul_sub,Nat.mul_one,← pow_add,Nat.sub_add_cancel hb,← hs]
    omega
  have hw := ExactFactors.weight_eq hr hs hd
  rw [prime_step (prime_iff.mpr ht) (odd_factor ho ht hd)] at hw
  apply pow_sub_one_cancel (i:=s-nextBlock r p q) hr.one_lt
    (ExactFactors.weight_pos hr hs ht hd)
  rw [hc,← hw,Nat.add_sub_cancel]
  exact divides hv

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.block_divides
