import A211384SuperTriplePairSemi

/-!
# An unbounded remainder after removing any one prime power
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

theorem row_pos (hn : 3≤N) (hp : p.Prime) (hd : p∣N) : 0<row N p := by
  have h₀ := apos (show 0<N by omega)
  rw [show a N=(a (N-1)/M N+1)*M N from recurrence _ hn] at h₀
  have h₁ := Nat.pos_of_mul_pos_left h₀
  rw [←(split hn hp hd).1] at h₁
  exact Nat.pos_of_mul_pos_right h₁

theorem Rich.remainder (h : Rich N C) (hn : 3≤N) (hp : p.Prime) (hd : p∣N)
    (hk : t.Prime) (ht : t∣row N p) (i : ℕ) :
    ∃ q, Nat.Prime q ∧ q∣N ∧ p≠q ∧ ¬t∣row N q ∧
      C < (row N p).gcd (row N q) ∧
      (row N p).gcd (row N q) ∣ row N p / (row N p).gcd (t^i) := by
  have he : ∃ q, Nat.Prime q ∧ q∣N ∧ ¬t∣row N q := by
    by_contra! he
    exact hk.ne_one (all_divide hn he)
  obtain ⟨q,hq,hq',ht'⟩ := he
  have hx : p≠q := by rintro rfl;contradiction
  refine ⟨q,hq,hq',hx,ht',h p q hp hd hq hq' hx,?_⟩
  have hc := ((hk.coprime_iff_not_dvd.mpr ht').pow_left i).symm
  have hc' := (hc.of_dvd_left (Nat.gcd_dvd_right (row N p) _)).of_dvd_right
    (Nat.gcd_dvd_right (row N p) _)
  let g := (row N p).gcd (t^i)
  apply Nat.dvd_of_mul_dvd_mul_right (show 0<g from Nat.gcd_pos_of_pos_left _ (row_pos hn hp hd))
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
  exact hc'.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)

theorem far_from_powers (hb : 0<B) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, Q 2 n=2 → 2<Q 2 (n-1) → ¬Failure (2*n) B →
      ∀ p t i b, Nat.Prime p → p∣n → Nat.Prime t → t∣row n p → 0<b → row n p ∣ t^i*b → C<b := by
  filter_upwards [rich hb C, no_semi hb, eventually_ge_atTop 3] with n h hs hn hv hw he p t i b hp hd ht hpos hpos' hdiv
  have h₁ := h hv hw he (hs hv hw he)
  have h₂ := row_pos hn hp hd
  obtain ⟨q,hq,hq',_,_,hg,hg'⟩ := h₁.remainder hn hp hd ht hpos i
  apply hg.trans_le
  apply Nat.le_of_dvd hpos'
  apply hg'.trans
  let g := (row n p).gcd (t^i)
  have h₀ := Nat.coprime_div_gcd_div_gcd (show 0<g from Nat.gcd_pos_of_pos_left _ h₂)
  apply h₀.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left (show 0<g from Nat.gcd_pos_of_pos_left _ h₂)
  rw [←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact hdiv

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.Rich.remainder
#print axioms SuperGrowth.Triple.PairWindow.far_from_powers
