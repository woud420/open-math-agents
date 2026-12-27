import A211384Track22RecoverPriorScale

/-!
# An arbitrarily sharp fixed exponent from a strictly larger scale
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem prior_bernoulli (x v : ℕ) :
    (x+v+1)*x^v ≤ (x+1)^(v+1) := by
  induction v with
  | zero => simp
  | succ v ih =>
    exact (by
      rw [Nat.pow_succ x]
      nlinarith [Nat.zero_le ((v+1)*x^v)] :
        (x+v.succ+1)*x^v.succ ≤ (x+v+1)*x^v*(x+1)).trans
      ((Nat.mul_le_mul_right _ ih).trans_eq (Nat.pow_succ _ _).symm)

theorem prior_amplify (hx : 0 < x) (hk : x < k) :
    3*x^(2*x) ≤ k^(2*x) := by
  have hv := prior_bernoulli x (2*x-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*x),
      show x+(2*x-1)+1=3*x by omega, Nat.mul_assoc,
      show x*x^(2*x-1)=x^(2*x) from Nat.pow_succ'.symm.trans
        (by rw [show (2*x-1).succ=2*x by omega])] at hv
  exact hv.trans (Nat.pow_le_pow_left hk _)

theorem prior_exponent (c k l m : ℕ) (hk : 0 < k) (_hl : 0 < l)
    (hm : 3^m < k^l) :
    ∀ᶠ z : ℕ in atTop, ∀ n p, Prior n → k < p → p*z ≤ n →
      c*z^m < Q p z^l := by
  let u := 2*3^m
  have hu : 0 < u := by unfold u;positivity
  have hh : 3^(m*u+1) ≤ k^(l*u) := by
    rw [Nat.pow_succ',Nat.pow_mul 3 m,Nat.pow_mul k l]
    exact prior_amplify (by positivity) hm
  filter_upwards [prior_record (m*u) (c^u) (2*k^(l*u)) (by positivity)] with z hz
  intro n p h hp hn
  obtain ⟨i,hi,hs,hq⟩ := hz
  rw [Nat.mul_assoc] at hs
  have hv := prior_transfer h (by omega) hk hs hp hn hh
  apply (Nat.pow_lt_pow_iff_left hu.ne').mp
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul (Q p z)]
  exact hq.trans_le hv

theorem prior_threshold (m c : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n p, Prior n → 3^m+1 < p → p*z ≤ n →
      c*z^m < Q p z := by
  simpa using prior_exponent c (3^m+1) 1 m (by positivity) (by decide) (by simp)

theorem prior_triple (c : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n p, Prior n → 3 ≤ p → p*z ≤ n →
      c*z^3 < Q p z^5 :=
  prior_exponent c 2 5 3 (by decide) (by decide) (by decide)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_bernoulli
#print axioms A211384Rounding.LastFall.prior_amplify
#print axioms A211384Rounding.LastFall.prior_exponent
#print axioms A211384Rounding.LastFall.prior_threshold
#print axioms A211384Rounding.LastFall.prior_triple
