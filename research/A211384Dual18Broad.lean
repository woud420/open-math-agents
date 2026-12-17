import A211384Dual18Scale

/-!
# A strictly earlier threshold crossing or a large gain at every quotient two

A tripling crossing at index d/2 is allowed because 3*(d/2)<2*d.
Small deletions cannot supply the required large prime powers.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

variable {B K : ℕ}

def Prior (d : ℕ) : Prop :=
  (∃ i, 2500000< i ∧ i<d ∧ A211384Jump17.Failure 2 12000 (2^36) i ∧
    TwoLoss 12000 (2^36) i) ∨
  (∃ i, 1664100< i ∧ 2*i≤d ∧ A211384Jump17.Failure 3 60000 (2^148) i ∧
    Witness 3 60000 (2^148) i)

theorem prior_of_joint (hi : 2500000<x) (hl : x<d)
    (hf : A211384Jump17.Failure 2 12000 (2^36) x) (hj : Joint x) : Prior d :=
  .inl ⟨x,hi,hl,hf,hf.both le_rfl hj⟩

theorem no_prior (he : ¬Prior d) : ¬EitherCross d := by
  rintro (⟨i,hi,hl,hf,hj⟩|⟨i,hi,hl,hf,hw⟩)
  · exact he (prior_of_joint hi hl hf hj)
  exact he (.inr ⟨i,hi,hl.le,hf,hw⟩)

theorem broad (hd : 7≤d) (hv : mult 2 d=2) (he : ¬Prior d) :
    Family d 2 d.primeFactors ∧ Joint d ∧
    (∀ p ∈ d.primeFactors, 12000≤d/p → 2^36 ≤ mult 2 (d/p)) := by
  have hd₀ := low_double hd hv
  have h := no_prior he
  have hw := prior_big h (by omega : 12000≤d-1) (by omega)
  have h₁ := Nat.mul_le_mul_right (a (d-1)) hw
  rw [←mult_eq] at h₁
  have h₂ := increasing (show 2*(d-1)<2*d by omega)
  rw [mult_eq 2 d,hv] at h₂
  have hg := greedy d (by omega)
  have ha : a d=M d := by
    rcases (drop_two (by omega) hv (by omega)).2.1 with hh|hh
    · exact hh
    omega
  refine ⟨full (by omega) (by rw [mult_eq 2,hv,ha]),?_,fun p hp hx => prior_big h hx
    (Nat.div_lt_self (by omega) (Nat.prime_of_mem_primeFactors hp).one_lt)⟩
  rcases two_first (n:=d) (N:=d+1) (by omega) (by omega) (by omega) with
    ⟨i,hi,hl,hf,hj⟩|⟨i,hi,hl,hf,hw⟩
  · by_cases h : i=d
    · rwa [←h]
    exact (he (prior_of_joint hi (by omega) hf hj)).elim
  exact (he (.inr ⟨i,hi,by omega,hf,hw⟩)).elim

theorem bound_of_gain (h : Family d 2 d.primeFactors)
    (hp : p∈largeRows d) (hk : 13≤K) (hs : ¬Grows d (K+1))
    (hl : ∀ i, 0< i → i≤K → i∣B) : mult 2 (d/p) ∣ 2*B := by
  have h₀ : need 2 (d/p)∣B := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro r k hr hd
    by_cases hk₀ : k=0
    · simp [hk₀]
    have hp' := (Finset.mem_filter.mp hp).1
    obtain ⟨q,hq,hne,h₁⟩ := h.need_share hp' hr (by omega) hd
    have hx := row_pos hp'
    apply hl _ (pow_pos hr.pos _)
    by_cases hq' : 8≤d/q
    · have h₂ := h₁.trans (share_dvd hx 2 (d/q))
      exact Nat.le_of_lt_succ ((Nat.le_of_dvd (gain_pos hx _) h₂).trans_lt
        (small_iff.mp hs _ hp _ (Finset.mem_filter.mpr ⟨hq,hq'⟩) hne))
    have h₂ : r^k∣a (d/q) := (h₁.trans (Nat.gcd_dvd_right ..)).trans
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..))
    exact ((Nat.le_of_dvd (pos _ (row_pos hq)) h₂).trans
      (increasing.monotone (by omega : d/q≤7))).trans (by rw [show a 7=13 by decide];exact hk)
  have h₃ : (mult 2 (d/p)).gcd 2 * need 2 (d/p) = mult 2 (d/p) :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  rw [←h₃]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) h₀

end A211384Dual18
#print axioms A211384Dual18.broad
#print axioms A211384Dual18.bound_of_gain
