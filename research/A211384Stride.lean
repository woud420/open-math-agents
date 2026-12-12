import A211384Hundred

/-!
# A short order test for divisors of the halfway index

If x divides 4^j-1 and 4^w ≤ x, round j up to a multiple i*w.
Then 4^(i*w) mod x is an actual power of four, since i*w-j < w.
We check these multiples by modular multiplication. This rules out
an entire interval of exponents using one residue per group of w.
-/

namespace A211384Stride
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Fifty

private def walk (x c : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 =>
    let v := (walk x c i * c) % x
    if v < c && v &&& (v-1) == 0 then 0 else v

private def run (x w k : ℕ) : Bool := 4^w ≤ x && walk x (4^w) k != 0

private def row (d : ℕ) : Bool :=
  let x := lookup (2*d)
  x%2 == 0 ||
    if d < 1500 then run x 14 1024
    else if d < 5000 then run x 32 448
    else if d < 10000 then run x 48 299
    else run x 64 224

private def check : ℕ → Bool
  | 0 => true
  | i+1 => check i && row (225+2*i)

set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

private theorem tested : check 12388 = true := by decide +kernel

private theorem walk_spec {x w k : ℕ} (hw : 0 < w) (hx : 4^w ≤ x)
    (hk : walk x (4^w) k ≠ 0) :
    walk x (4^w) k = 4^(w*k) % x ∧
    ∀ j, 0 < j → j ≤ w*k → ¬ 4^j ≡ 1 [MOD x] := by
  induction k with
  | zero =>
    have : 1 < x := (one_lt_pow₀ (by decide : 1 < (4:ℕ)) hw.ne').trans_le hx
    simp [walk, Nat.mod_eq_of_lt this]
    intros; omega
  | succ i ih =>
    have hprev : walk x (4^w) i ≠ 0 := by
      intro hz
      apply hk
      rw [walk,hz,zero_mul,Nat.zero_mod]
      split <;> rfl
    obtain ⟨hval,hsmall⟩ := ih hprev
    have hs : walk x (4^w) (i+1) =
        (if (4^(w*(i+1))%x) < 4^w && (4^(w*(i+1))%x) &&& (4^(w*(i+1))%x-1) == 0
          then 0 else 4^(w*(i+1))%x) := by
      rw [walk,hval,Nat.mul_succ,pow_add,Nat.mod_mul_mod]
    rw [hs] at hk ⊢
    split at hk
    · contradiction
    next h =>
      rw [if_neg h]
      refine ⟨rfl,?_⟩
      intro j hj hle hm
      by_cases hle' : j ≤ w*i
      · exact hsmall j hj hle' hm
      let t := w*(i+1)-j
      have ht : t < w := by unfold t; rw [Nat.mul_succ] at *; omega
      have hlt := Nat.pow_lt_pow_right (by decide : 1 < (4:ℕ)) ht
      have heq : 4^(w*(i+1))%x = 4^t := by
        have hh : 4^(w*(i+1)) ≡ 4^t [MOD x] := by
          have ht' : w*(i+1) = j+t := by unfold t; omega
          rw [ht',pow_add]
          simpa using hm.mul_right (4^t)
        exact Eq.trans hh (Nat.mod_eq_of_lt (hlt.trans_le hx))
      apply h
      rw [heq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
      refine ⟨hlt,?_⟩
      rw [show (4:ℕ)=2^2 by decide,← pow_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]

private theorem sound {x w k j : ℕ} (h : run x w k = true) (hj : 0 < j) (hu : j ≤ w*k) :
    ¬ 4^j ≡ 1 [MOD x] := by
  simp only [run,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
  have hw : 0 < w := Nat.pos_of_mul_pos_right (hj.trans_le hu)
  exact (walk_spec hw h.1 h.2).2 j hj hu

private theorem checked {i k : ℕ} (hk : check k = true) (hi : i < k) :
    row (225+2*i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [check,Bool.and_eq_true] at hk
    by_cases h : i = k
    · rw [h]; exact hk.2
    exact ih hk.1 (by omega)

theorem gap {d j : ℕ} (hl : 225 ≤ d) (hu : d ≤ 25000) (ho : Odd d)
    (hj : 0 < j) (hd : a (2*d) ∣ 4^j-1) : 14336 < j := by
  by_contra! h
  rw [Nat.odd_iff] at ho
  have hr := checked tested (by omega : (d-225)/2 < 12388)
  rw [show 225+2*((d-225)/2) = d by omega,row,exact_lookup _ (by omega) (by omega)] at hr
  have hm : 4^j ≡ 1 [MOD a (2*d)] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr hd).symm
  have h2 : a (2*d) % 2 ≠ 0 := by
    intro ht
    have := (Nat.dvd_of_mod_eq_zero ht).trans hd
    have ht' : 2 ∣ 4^j := (by decide : 2 ∣ 4).trans (dvd_pow_self _ hj.ne')
    have := Nat.one_le_pow j 4 (by decide)
    omega
  simp only [Bool.or_eq_true,beq_iff_eq,h2,false_or] at hr
  split_ifs at hr <;> exact sound hr hj (by omega) hm

end A211384Stride
