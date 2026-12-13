import A211384Super

/-!
# A compact prefix evaluator for the sequence

Use the divisor-pair lemma of A211384Prefix.lean. Up to a fixed
cutoff every proper divisor either lies below the square root or
is the complement of one that does.
-/

namespace A211384Product.Table
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Each possible divisor between 2 and the cutoff also contributes its cofactor. -/
def modAux (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 =>
    let d := i+2
    let t := modAux f n i
    if d < n && n % d == 0 then Nat.lcm t (Nat.lcm (f d) (f (n/d))) else t

private theorem aux_upper {f : ℕ → ℕ} {n : ℕ} (hn : 3 ≤ n)
    (hf : ∀ d, 0 < d → d < n → f d = a d) (k : ℕ) :
    modAux f n k ∣ n.properDivisors.lcm a := by
  induction k with
  | zero => exact one_dvd _
  | succ i ih =>
    rw [modAux]
    split
    · next h =>
        simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
        obtain ⟨hlt,hmod⟩ := h
        have hd := Nat.dvd_of_mod_eq_zero hmod
        have hc := Nat.div_lt_self (by omega : 0 < n) (show 1 < i+2 by omega)
        rw [hf _ (by omega) hlt,hf _ (Nat.div_pos hlt.le (by omega)) hc]
        exact Nat.lcm_dvd ih (Nat.lcm_dvd
          (Finset.dvd_lcm (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩))
          (Finset.dvd_lcm (Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hd,hc⟩)))
    · exact ih

private theorem aux_lower {f : ℕ → ℕ} {n d k : ℕ}
    (hd : d ∣ n) (hlt : d < n) (hd2 : 2 ≤ d) (hdk : d ≤ k+1) :
    f d ∣ modAux f n k ∧ f (n/d) ∣ modAux f n k := by
  induction k with
  | zero => omega
  | succ i ih =>
    rw [modAux]
    by_cases heq : d = i+2
    · subst d
      simp only [hlt,decide_true,Nat.mod_eq_zero_of_dvd hd,beq_self_eq_true,Bool.true_and,ite_true]
      exact ⟨(Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_right ..),
        (Nat.dvd_lcm_right ..).trans (Nat.dvd_lcm_right ..)⟩
    · obtain ⟨h₁,h₂⟩ := ih (by omega)
      split
      · exact ⟨h₁.trans (Nat.dvd_lcm_left ..),h₂.trans (Nat.dvd_lcm_left ..)⟩
      · exact ⟨h₁,h₂⟩

theorem modAux_eq {f : ℕ → ℕ} {n k : ℕ} (hn : 3 ≤ n)
    (hk : n < (k+2)^2) (hf : ∀ d, 0 < d → d < n → f d = a d) :
    modAux f n k = n.properDivisors.lcm a := by
  apply Nat.dvd_antisymm (aux_upper hn hf k)
  apply Finset.lcm_dvd
  intro d hm
  obtain ⟨hd,hlt⟩ := Nat.mem_properDivisors.mp hm
  have hd0 := Nat.pos_of_mem_properDivisors hm
  by_cases hd1 : d = 1
  · rw [hd1, show a 1 = 1 by decide]; exact one_dvd _
  rw [← hf d hd0 hlt]
  by_cases hdk : d ≤ k+1
  · exact (aux_lower hd hlt (by omega) hdk).1
  have hc := Nat.div_lt_self (by omega : 0 < n) (show 1 < d by omega)
  have he := Nat.mul_div_cancel' hd
  have h2 : 2 ≤ n/d := by
    by_contra! h
    have := Nat.mul_le_mul_left d (show n/d ≤ 1 by omega)
    omega
  have hc' : n/d ≤ k+1 := by
    by_contra! h
    have hh := Nat.mul_le_mul (show k+2 ≤ d by omega) (show k+2 ≤ n/d by omega)
    rw [he,← sq] at hh
    omega
  have h := (aux_lower (f:=f) (Nat.div_dvd_of_dvd hd) hc h2 hc').2
  rwa [Nat.div_div_self hd (by omega)] at h


def check (k : ℕ) (f : ℕ → ℕ) : ℕ → Bool
  | 0 => f 1 == 1 && f 2 == 3
  | i+1 =>
    let t := modAux f (i+3) k
    check k f i && (f (i+3) == (f (i+2)/t+1)*t)

theorem tabulated {k i : ℕ} {f : ℕ → ℕ} (hi : i+2 < (k+2)^2)
    (hc : check k f i = true) : ∀ n, 0<n → n ≤ i+2 → f n = a n := by
  induction i with
  | zero =>
    rw [check,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hc
    intro n hn hn'
    rcases show n=1 ∨ n=2 by omega with rfl|rfl
    · exact hc.1.trans (by decide)
    exact hc.2.trans (by decide)
  | succ i ih =>
    rw [check,Bool.and_eq_true,beq_iff_eq] at hc
    have h' := ih (by omega) hc.1
    have hh := modAux_eq (n:=i+3) (k:=k) (by omega) hi
      (f:=f) (fun d hd hd' => h' d hd (by omega))
    intro n hn hn'
    by_cases h₀ : n ≤ i+2
    · exact h' _ hn h₀
    have he : n=i+3 := by omega
    subst n
    rw [hc.2,hh,recurrence _ (by omega),show i+3-1=i+2 by omega,
      h' _ (by omega) le_rfl]

end A211384Product.Table
