import A211384Track22FinitePowerQuotientPosition

/-!
# Comparing terminal positions from any two pairs

If neither deletion lowers excess, their fractional positions
and their rounded exponents are ordered in opposite directions.
-/

namespace A211384Rounding.PowerLoss

variable {n p q r s x y u v : ℕ}

def nextBlock (r p q : ℕ) : ℕ :=
  ExactFactors.weight r p * (ExactFactors.weight r q / ExactFactors.weight r p + 1)

theorem block_at (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (hl : p < q)
    (hx : n = p*q*x) (he : excess r n = excess r x) :
    q%(p-1)*x < n ∧ a n = a (n - q%(p-1)*x) + r^(s-nextBlock r p q) := by
  have hi : p*q ∣ n := ⟨_,hx⟩
  have hdp := Nat.dvd_trans (Nat.dvd_mul_right ..) hi
  have hdq := Nat.dvd_trans (Nat.dvd_mul_left ..) hi
  have hp₃ := odd_factor ho hp hdp
  have hx₀ := Nat.pos_of_mul_pos_left (hx ▸ hn : 0 < p*q*x)
  have ha := ExactFactors.weight_eq hr hs hdp
  have hb := ExactFactors.weight_eq hr hs hdq
  rw [hx]
  refine ⟨Nat.mul_lt_mul_of_pos_right ((pair_remainder hp hp₃ hq hl).2.1.trans_le
      (Nat.le_mul_of_pos_right _ hq.pos)) hx₀,?_⟩
  exact quotient_position (hx ▸ ho) hr (hx ▸ hs) hp hq hl hx₀ ha hb (hx ▸ he)

theorem block_order (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (hu : u.Prime) (hv : v.Prime)
    (hl : p < q) (hk : u < v) (hx : n = p*q*x) (hy : n = u*v*y)
    (ha : q%(p-1)*x < v%(u-1)*y)
    (he : excess r n = excess r x) (hf : excess r n = excess r y) :
    nextBlock r u v < nextBlock r p q := by
  obtain ⟨hc,h₁⟩ := block_at hn ho hr hs hp hq hl hx he
  obtain ⟨_,h₂⟩ := block_at hn ho hr hs hu hv hk hy hf
  have := strict_index (Nat.sub_lt_sub_left hc ha)
  by_contra! h
  have := Nat.pow_le_pow_right hr.pos (Nat.sub_le_sub_left h s)
  omega

theorem deletion_test (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (hu : u.Prime) (hv : v.Prime)
    (hl : p < q) (hk : u < v) (hx : n = p*q*x) (hy : n = u*v*y)
    (ha : q%(p-1)*x < v%(u-1)*y)
    (hb : nextBlock r p q ≤ nextBlock r u v) :
    excess r x < excess r n ∨ excess r y < excess r n := by
  by_contra! hd
  have hdx : x ∣ n := ⟨_, hx.trans (Nat.mul_comm ..)⟩
  have hdy : y ∣ n := ⟨_, hy.trans (Nat.mul_comm ..)⟩
  exact hb.not_gt (block_order hn ho hr hs hp hq hu hv hl hk hx hy ha
    (le_antisymm hd.1 (excess_mono hn ho hr hs hdx (dvd_refl _)))
    (le_antisymm hd.2 (excess_mono hn ho hr hs hdy (dvd_refl _))))

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.deletion_test
