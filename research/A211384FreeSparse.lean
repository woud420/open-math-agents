import A211384FreeJump

/-!
# Sparse bounds for arbitrary unit steps at prime squares

Keep exact rounding at any selected set of indices between b and p²−2.
At other indices bound the increment between 1 and M(i). Applying the
last rounding at p²−1 then gives bounds for its integer multiplier.
A unit step would put that multiplier in one prescribed residue class.
This yields an exclusion certificate with just the selected pivots,
an earlier prefix and a single small offset modulo a(p).
-/

namespace A211384FreeSparse
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 900000

def bounds (P : Finset ℕ) (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a b, a b)
  | i+1 =>
    let prev := bounds P b i
    let j := b+i+1
    let M := modulus j
    if j ∈ P then ((prev.1 / M + 1) * M, (prev.2 / M + 1) * M)
    else (prev.1 + 1, prev.2 + M)

theorem brackets (P : Finset ℕ) {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    (bounds P b i).1 ≤ a (b+i) ∧ a (b+i) ≤ (bounds P b i).2 := by
  induction i with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ i ih =>
    rw [show b+(i+1)=b+i+1 by omega, bounds]
    split
    · rw [recurrence (b+i+1) (by omega), Nat.add_sub_cancel]
      exact ⟨Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.div_le_div_right ih.1)),
        Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.div_le_div_right ih.2))⟩
    · have hl := increasing (show b+i < b+i+1 by omega)
      have hu := step_bound (b+i+1) (by omega)
      rw [Nat.add_sub_cancel] at hu
      exact ⟨Nat.succ_le_of_lt (ih.1.trans_lt hl), hu.trans (Nat.add_le_add_right ih.2 _)⟩

theorem offset {X M t d T : ℕ} (hT : t ≤ T) (hd : d < X)
    (hw : X ∣ M*(t+d)+1) (hu : X ∣ M*T+1) : t+d ≤ T := by
  have hc : X.Coprime M := by
    have h₀ : (M*(t+d)).Coprime (M*(t+d)+1) := Nat.coprime_self_add_right.mpr
      (Nat.coprime_one_right _)
    exact (h₀.of_dvd_left (dvd_mul_right _ _)).symm.of_dvd_left hw
  have h : T ≡ t+d [MOD X] := Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel' 1 (hu.modEq_zero_nat.trans hw.modEq_zero_nat.symm))
  by_contra! hlt
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((Nat.modEq_iff_dvd' hlt.le).mp h)
  omega

theorem sparse {p b d : ℕ} (P : Finset ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hb : 2 ≤ b) (hk : b ≤ p^2-2) (hd : d < a p)
    (hu : a (p^2) = a (p^2-1)+1) :
    let M := modulus (p^2-1)
    let v := bounds P b (p^2-2-b)
    let t := v.1 / M + 1
    a p ∣ M*(t+d)+1 → t+d ≤ v.2 / M + 1 := by
  have h := unit_iff_prime_power (k:=1) hp (by nlinarith : 3 ≤ p^2)
  rw [pow_one] at h
  have hdiv := h.mp hu
  have hs : 3 ≤ p^2-1 := by
    have : 9 ≤ p^2 := by nlinarith
    omega
  rw [recurrence _ hs, show p^2-1-1 = p^2-2 by omega, mul_comm] at hdiv
  obtain ⟨hl,hr⟩ := brackets P hb (p^2-2-b)
  rw [Nat.add_sub_of_le hk] at hl hr
  intro M v t hw
  exact (offset (Nat.succ_le_succ (Nat.div_le_div_right hl)) hd hw hdiv).trans
    (Nat.succ_le_succ (Nat.div_le_div_right hr))

end A211384FreeSparse
