import A211384SmallExponent
import A211384GapDescent

/-!
# Exponents at unit steps, with no prime-power assumption on the base

The failed return modulo a(d) excludes every divisor of M as an
exponent. This includes every m from 1 through 256.
-/

namespace A211384SmallExponent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384Million

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

private theorem scan_sound {s i p : ℕ} (h : scan s i = true)
    (hl : s < p) (hu : p ≤ s+i) : row p = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases le_or_gt p (s+i) with h'|h'
    · exact ih h.1 h'
    rw [show p=s+i+1 by omega]
    exact h.2


private theorem small : ∀ i : Fin 257, 0 < i.val → M % i.val = 0 := by
  decide +kernel

theorem divides {m : ℕ} (hm : 0 < m) (ht : m ≤ 256) : m ∣ M :=
  Nat.dvd_of_mod_eq_zero (small ⟨m,by omega⟩ hm)

variable (hf : ∀ n : ℕ, 0 < n → n ≤ 500000 → lookup n = a n)

include hf in
theorem exclude {p m : ℕ} (hp : p.Prime) (hl : 1000 < p) (hk : p ≤ 500000)
    (hu : a (p^2) = a (p^2-1)+1) (he : a (p^2) = (a p)^m) : ¬ m ∣ M := by
  intro hm
  have hr := scan_sound step99 hl (by omega)
  simp only [row,prime_passes hp (by omega),Bool.not_true,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true'] at hr
  obtain ⟨⟨⟨hd,hd'⟩,hdiv⟩,hr⟩ := hr
  rw [hf p hp.pos hk,hf (divisor p) (by omega) hd'] at hr
  have h : 1 < a (divisor p) := lt_of_lt_of_le hd (increasing.id_le _)
  have h₁ := A211384OrderSquare.forced_order (Nat.dvd_of_mod_eq_zero hdiv) (dvd_refl _) he hu
  have h₂ := (A211384OrderData.returns_iff _ _ M h).mpr
    (orderOf_dvd_iff_pow_eq_one.mp (h₁.trans hm))
  rw [h₂] at hr
  contradiction

include hf in
theorem lower {p m : ℕ} (hp : p.Prime) (hl : 1000 < p) (hk : p ≤ 500000)
    (hu : a (p^2) = a (p^2-1)+1) (he : a (p^2) = (a p)^m) : 256 < m := by
  have hm : 0 < m := by
    by_contra! h
    rw [show m=0 by omega,pow_zero] at he
    have hh : p^2 ≤ a (p^2) := increasing.id_le _
    nlinarith
  exact lt_of_not_ge (fun h => exclude hf hp hl hk hu he (divides hm h))

end A211384SmallExponent
