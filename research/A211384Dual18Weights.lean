import A211384Dual18Sharp
import A211384TriPrimeBelow

/-!
# Simultaneous constraints on the three semiprime roundings
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


/-- Greedy multiplier at an index. -/
def weight (x : ℕ) : ℕ := a x / M x

theorem weight_eq (hx : 3≤x) : M x * weight x = a x :=
  Nat.mul_div_cancel' (modulus_dvd hx)

theorem weight_pos (hx : 3≤x) : 0<weight x := by
  apply Nat.pos_of_mul_pos_left (a:=M x)
  rw [weight_eq hx]
  exact pos _ (by omega)

/-- If both semiprime factors occur in terms with smaller valuation,
the prime must come from the greedy multiplier. -/
theorem at_weight (hp : p.Prime) (hq : q.Prime)
    (hy : 0<y) (hv : 0<v) (hy' : p∣y) (hv' : q∣v)
    (hu : val y r < val (p*q) r) (hw : val v r < val (p*q) r) : r ∣ weight (p*q) := by
  have h₀ : 3≤p*q := (by decide : 3≤2*2).trans (Nat.mul_le_mul hp.two_le hq.two_le)
  have h₁ := (Nat.factorization_le_iff_dvd (modulus_pos h₀).ne'
    (Nat.lcm_pos (pos _ hp.pos) (pos _ hq.pos)).ne').mpr (semi_upper hp hq) r
  rw [Nat.factorization_lcm (pos _ hp.pos).ne' (pos _ hq.pos).ne',
    Finsupp.sup_apply] at h₁
  have h₂ := (Nat.factorization_le_iff_dvd (pos _ hp.pos).ne'
    (pos _ hy).ne').mpr (term_dvd hy') r
  have h₃ := (Nat.factorization_le_iff_dvd (pos _ hq.pos).ne'
    (pos _ hv).ne').mpr (term_dvd hv') r
  by_contra h
  have h₄ : val (p*q) r = (M (p*q)).factorization r := by
    rw [val,←weight_eq h₀,Nat.factorization_mul (modulus_pos h₀).ne'
      (weight_pos h₀).ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd h,Nat.add_zero]
  rw [h₄] at hu hw
  exact (max_lt (h₂.trans_lt hu) (h₃.trans_lt hw)).not_ge h₁

theorem three_weight (hp : p.Prime) (hq : q.Prime)
    (hp' : 3≤p) (hq' : 3≤q) (hk : 3^k∣a (p*q)) : 3^k ∣ weight (p*q) := by
  have h₀ : 3≤p*q := (by decide : 3≤2*2).trans (Nat.mul_le_mul hp.two_le hq.two_le)
  have h₁ : ¬3∣M (p*q) := by
    intro h
    exact (Nat.prime_three.dvd_mul.mp ((h.trans (semi_upper hp hq)).trans
      (Nat.lcm_dvd_mul ..))).elim (three_not_prime_term hp hp') (three_not_prime_term hq hq')
  rw [←weight_eq h₀] at hk
  exact ((Nat.prime_three.coprime_iff_not_dvd.mpr h₁).pow_left k).dvd_of_dvd_mul_left hk

theorem Ladder.weights (h : Ladder (q*r) (p*r) (p*q))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp' : 3≤p) (hq' : 3≤q) (hr' : 3≤r) :
    15 ∣ weight (q*r) ∧ 9 ∣ weight (p*r) ∧ 6 ∣ weight (p*q) := by
  have hx := Nat.mul_pos hq.pos hr.pos
  have hy := Nat.mul_pos hp.pos hr.pos
  have hv := Nat.mul_pos hp.pos hq.pos
  have h₀ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 (q*r)))
  rw [mult_eq 2 (q*r),h.qx] at h₀
  have h₁ := h.three_dvd hx hv
  have h₂ : 1≤val (p*q) 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (k:=1) (pos _ hv).ne').mp h₁
  have h₃ := (Nat.prime_three.pow_dvd_iff_le_factorization (k:=2) (pos _ hy).ne').mpr
    (Nat.succ_le_of_lt (h₂.trans_lt h.three.2))
  have h₄ := at_weight hq hr (r:=5) hv hy
    (dvd_mul_left ..) (dvd_mul_left ..) (h.five.1.trans_lt h.five.2) h.five.2
  have h₅ := at_weight hp hq (r:=2) hy hx (dvd_mul_right ..) (dvd_mul_right ..)
    (h.two.1.trans_lt h.two.2) h.two.2
  exact ⟨(by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd
    (three_weight hq hr hq' hr' (k:=1) (by omega)) h₄,
    three_weight hp hr hp' hr' h₃,
    (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h₅
      (three_weight hp hq hp' hq' (k:=1) h₁)⟩

end A211384Dual18
#print axioms A211384Dual18.Ladder.weights
