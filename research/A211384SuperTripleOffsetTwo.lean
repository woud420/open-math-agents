import A211384SuperTripleOffsetWitness

/-!
# Two unbounded cofactors and a large surviving contribution at every divisor
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

open PairWindow

theorem rows_above (C A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 2≤t → Q t n<Q t (n-1) → Q t n≤C →
      ∀ p : ℕ, 2≤p → p∣n → A<row n p := by
  filter_upwards [uniform_drop C (A^2)] with n h t ht hw hv p hp hd
  have h₀ := h t ht hw hv p hp hd
  have h₁ : A^2 < p^(A^2) :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp _)
  by_contra! h₂
  exact h₁.not_ge ((Nat.le_mul_of_pos_right _ (apos (by omega : 0<p))).trans
    (h₀.le.trans (Nat.pow_le_pow_left h₂ _)))

theorem contributes (C A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 2≤t → Q t n<Q t (n-1) → Q t n≤C →
      ∀ p : ℕ, 2≤p → p∣n →
        ∃ q : ℕ, q.Prime ∧ q∣n ∧ p≠q ∧ A<n/q ∧ A<missing n p q ∧
          missing n p q∣row n p ∧ ¬a (n/q)∣A.factorial*a (n/p) := by
  let L := A.factorial*a A.factorial
  have hl : 0<L := Nat.mul_pos (Nat.factorial_pos _) (apos (Nat.factorial_pos _))
  filter_upwards [rows_above C L,eventually_gt_atTop 0] with n h hn t ht hw hv p hp hd
  have hg := h t ht hw hv p hp hd
  obtain ⟨q,hq,hq',he,hs,hx⟩ := supplies hn hp hd
    (show ¬row n p∣L from fun hh => hg.not_ge (Nat.le_of_dvd hl hh))
  have h₁ := Nat.div_pos (Nat.le_of_dvd hn hq') hq.pos
  have h₂ : missing n p q∣a (n/q) := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have h₃ := Nat.pos_of_dvd_of_pos h₂ (apos h₁)
  have h₄ : ¬missing n p q∣A.factorial := fun e => hx (dvd_mul_of_dvd_left e _)
  refine ⟨q,hq,hq',he,?_,lt_of_not_ge (fun e => h₄ (Nat.dvd_factorial h₃ e)),hs,
    fun h₅ => h₄ ((missing_iff hn hq hq').mpr h₅)⟩
  exact lt_of_not_ge fun e => hx (dvd_mul_of_dvd_right
    (h₂.trans (term_dvd (Nat.dvd_factorial h₁ e))) _)

theorem two_large (C A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 2≤t → Q t n<Q t (n-1) → Q t n≤C →
      ∃ p q : ℕ, p.Prime ∧ p∣n ∧ q.Prime ∧ q∣n ∧ p≠q ∧
        A<n/p ∧ A<n/q ∧ A<missing n p q := by
  filter_upwards [contributes C (A+1),eventually_gt_atTop 1] with n h hn t ht hw hv
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  obtain ⟨p,hp,hp',_,hu,_⟩ := h t ht hw hv r hr.two_le hd
  obtain ⟨q,hq,hq',he,hu',hg,_⟩ := h t ht hw hv p hp.two_le hp'
  exact ⟨p,q,hp,hp',hq,hq',he,by omega,by omega,by omega⟩

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.rows_above
#print axioms SuperGrowth.Triple.Offset.contributes
#print axioms SuperGrowth.Triple.Offset.two_large
