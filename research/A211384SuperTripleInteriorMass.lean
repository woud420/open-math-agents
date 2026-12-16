import A211384SuperTripleInteriorShared

/-!
# A lower bound on the total increments at simultaneous quotient falls
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

open Finset
variable {s : Finset ℕ}

theorem rise (hv : Q 2 n=2) (hb : b≤c)
    (hl : ∀ p ∈ s, n<p*b ∧ p*c<2*n) (hn : 0<n) :
    a c ≤ (a b + mass s b c)*2^s.card := by
  have hu : value s c ≤ 2^s.card * value s b := by
    unfold value
    rw [←Finset.prod_const,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro p hp
    have he := increasing (hl p hp).2
    rw [←mul_Q 2 n,hv] at he
    exact he.le.trans (Nat.mul_le_mul_left _ (increasing (hl p hp).1).le)
  have hv' : 0<value s b :=
    prod_pos (fun p hp => apos (hn.trans (hl p hp).1))
  apply Nat.le_of_mul_le_mul_right _ hv'
  rw [mul_assoc]
  exact (accumulate s hb).trans (Nat.mul_le_mul_left _ hu)

theorem common_sum (hv : Q 2 n=2) (hb : b≤c)
    (hl : ∀ p ∈ s, n<p*b ∧ p*c<2*n) (hn : 0<n)
    (hg : 2^(s.card+1)*a b < a c) :
    a c < 2^(s.card+1) * mass s b c := by
  have h := rise hv hb hl hn
  rw [pow_succ] at hg ⊢
  rw [add_mul] at h
  linarith only [h,hg]

theorem term_cap (hd : 3≤d) : a d - a (d-1) ≤ M d := by
  have hh : a d = (a (d-1)/M d+1)*M d := recurrence d hd
  rw [add_mul,one_mul] at hh
  have := Nat.div_mul_le_self (a (d-1)) (M d)
  omega

theorem large_step (hv : Q 2 n=2) (hb : b≤c) (hb' : 2≤b)
    (hl : ∀ p ∈ s, n<p*b ∧ p*c<2*n) (hn : 0<n)
    (hg : 2^(s.card+1)*a b < a c) :
    ∃ d ∈ Ioc b c, Shared s d ∧
      a c < 2^(s.card+1)*((c-b)*(a d-a (d-1))) ∧ a d - a (d-1) ≤ M d := by
  have h := common_sum hv hb hl hn hg
  by_contra! he
  apply h.not_ge
  unfold mass
  rw [Finset.mul_sum]
  have hh : (c-b)*∑ d ∈ Ioc b c, 2^(s.card+1)*
      (if ∀ p ∈ s, Q p d < Q p (d-1) then a d - a (d-1) else 0) ≤ (c-b)*a c := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _d ∈ Ioc b c, a c := by
        apply sum_le_sum
        intro d hd
        split
        · rename_i hs
          have ht := he d hd hs
          have hx := (Finset.mem_Ioc.mp hd).1
          rw [mul_left_comm]
          exact le_of_not_gt fun hh => (ht hh).not_ge (term_cap (by omega))
        simp
      _ = _ := by simp
  have hc : b<c := by
    by_contra! h'
    have he' := Nat.le_antisymm hb h'
    subst c
    simp [mass] at h
  exact Nat.le_of_mul_le_mul_left hh (by omega)

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.rise
#print axioms SuperGrowth.Triple.Interior.common_sum
#print axioms SuperGrowth.Triple.Interior.large_step
