import A211384Track22FiniteTieBoostGap
import A211384Track22FiniteTiePrice

/-!
# Descent via projected divisor counts and the predecessor gcd
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_gap_descent (h : Peak 2 q z) (hw : Widest 2 q z)
    (hz : 26≤z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q) (ho : 4∣z)
    (hm : s*(3*Nat.log 2 z-1)≤(tieBlocks z).card)
    (hl : 0<s) (hd : d∣z) (hk : k∣z-1)
    (hg : Q 2 z≤(Nat.gcd (Q d (q-1)) (Q k q))^s) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz (fun hn=>odd_prime_not_even (prime_iff.mpr hn) (by omega) (by omega))
  intro hf
  have hu := (h.tie_gap_weight hz (by omega) hs hf he hq).2.1
  have ht := h.tie_gap_tight hw hz (by omega) hs hf he hq ho hm hl
  exact Nat.not_le_of_lt ht (Nat.le_trans hg
    (Nat.pow_le_pow_left (tie_divisors h.pair.right.large hd hk hu) _))

theorem Peak.tie_gap_small (h : Peak 2 q z) (hw : Widest 2 q z)
    (hz : 26≤z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q) (ho : 4∣z)
    (hm : s*(3*Nat.log 2 z-1)≤(tieBlocks z).card)
    (hl : 0<s) (hg : Q 2 z≤2^s) :
    (FailedComposite 2 q z ∧ Earlier (2*q*z)) ∨
      (Q z (q-1)=Q (z-1) q+1 ∧
      ∀ d k, d∣z → k∣z-1 → Nat.Coprime (Q d (q-1)) (Q k q)) := by
  by_cases hf : (test 2 q z).fits (a (z-1)+2)
  · right
    have hu := (h.tie_gap_weight hz (by omega) hs hf he hq).2.1
    have ht := h.tie_gap_tight hw hz (by omega) hs hf he hq ho hm hl
    have hd := Nat.lt_of_not_ge (fun hx=>Nat.not_le_of_lt ht
      (Nat.le_trans hg (Nat.pow_le_pow_left hx _)))
    refine ⟨by unfold tieGap at *;omega,fun d k ha hb=>?_⟩
    have hv := tie_divisors h.pair.right.large ha hb hu
    have hp := q_pos (Nat.pos_of_dvd_of_pos ha (by omega : 0<z)) (by have := h.pair.right.large;omega : 0<q-1)
    have := Nat.gcd_pos_of_pos_left (Q k q) hp
    exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  exact .inl (h.test_descent hz (fun hn=>odd_prime_not_even (prime_iff.mpr hn) (by omega)
    (by omega)) hf)

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_gap_descent
#print axioms A211384Rounding.Peak.tie_gap_small
