import A211384Track22FinitePowerQuotientAvoid

/-!
# Obstructions to an equality of excesses

The weight of q cannot divide the rounded weight. Nor can
the weight of a prime t whose term is at least a(q)^2.
No alignment or unit step is assumed.
-/

namespace A211384Rounding.PowerLoss

variable {n p q t r s x y j i : ℕ}

theorem block_excess (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (hl : p < q)
    (hx : n = p*q*x) (ht : t.Prime) (hd : t ∣ n)
    (hv : t-1 ∣ n-q%(p-1)*x)
    (hw : ¬ExactFactors.weight r t ∣ nextBlock r p q) :
    excess r x < excess r n := by
  have hdx : x ∣ n := ⟨_,hx.trans (Nat.mul_comm ..)⟩
  exact (excess_mono hn ho hr hs hdx (dvd_refl _)).lt_of_ne
    (fun he => hw (block_divides hn ho hr hs hp hq hl hx he.symm ht hd hv))

theorem within_double (ha : i < j) (hb : j < 2*i) : ¬i ∣ j := by
  rintro ⟨u,rfl⟩
  have hc : 1 < u := Nat.lt_of_mul_lt_mul_left
    (show i*1 < i*u by rwa [Nat.mul_one])
  rw [Nat.mul_comm 2] at hb
  exact hb.not_ge (Nat.mul_le_mul_left i hc)

theorem block_self (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (hl : p < q)
    (hx : n = p*q*x) (hv : q-1 ∣ (p-q%(p-1))*x) :
    excess r x < excess r n := by
  have hi : p*q ∣ n := ⟨_,hx⟩
  have hd := Nat.dvd_trans (Nat.dvd_mul_left ..) hi
  obtain ⟨h₁,h₂,_⟩ := block_bounds hn ho hr hs hp hq hl hx
  apply block_excess hn ho hr hs hp hq hl hx hq hd _ (within_double h₁ h₂)
  have hp₃ := odd_factor ho hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hi)
  have hw := (pair_remainder hp hp₃ hq hl).2.1
  have := Nat.le_mul_of_pos_right p hq.pos
  have ha : q-1 ∣ (p*(q-1))*x :=
    Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
  rw [hx,← Nat.sub_mul,show p*q-q%(p-1)=p*(q-1)+(p-q%(p-1)) by
    rw [Nat.mul_sub,Nat.mul_one];omega,Nat.add_mul]
  exact dvd_add ha hv

theorem block_large (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (hl : p < q)
    (hx : n = p*q*x) (ht : t.Prime) (hd : t ∣ n)
    (hv : t-1 ∣ n-q%(p-1)*x) (ha : a q^2 ≤ a t) :
    excess r x < excess r n := by
  have hi : p*q ∣ n := ⟨_,hx⟩
  have hdq := Nat.dvd_trans (Nat.dvd_mul_left ..) hi
  rw [ExactFactors.weight_eq hr hs hdq,ExactFactors.weight_eq hr hs hd,← pow_mul,
    Nat.mul_comm _ 2] at ha
  have hw := (Nat.pow_le_pow_iff_right hr.one_lt).mp ha
  obtain ⟨h₁,h₂,_⟩ := block_bounds hn ho hr hs hp hq hl hx
  exact block_excess hn ho hr hs hp hq hl hx ht hd hv
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.block_self
#print axioms A211384Rounding.PowerLoss.block_large
