import A211384Reflect19FallCases

/-!
# A proper divisor test at the saturated prime cofactor

For l=sr and V=a(l), the earlier quotient Q_s(r) factors as
(Q_r(p)/a(r)) Q_s(rp). The first factor is a positive integer
by coprimality at the bad step. For an aligned odd prime r
it is at least two, unless rp is itself an earlier bad step.
-/

namespace A211384Reflect19

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global
set_option maxHeartbeats 2500000

variable {n p q l V c i j r s R k : ℕ}


namespace Aligned
variable {T W H : ℕ}

theorem divisor_factor (h : Aligned n p q l V) (he : V=a l)
    (hl : l=s*r) (hr : 0<r) :
    ∃ z, 0<z ∧ mult r p=z*a r ∧ mult s r=z*mult s (r*p) := by
  have h₀ : r∣l := by rw [hl];exact dvd_mul_left ..
  have h₁ : a r∣mult r p := (h.coprime.2.1.symm.of_dvd_left
    (term_dvd h₀)).dvd_of_dvd_mul_right
    (by rw [←mult_eq];exact term_dvd (dvd_mul_right ..))
  obtain ⟨z,hz⟩ := h₁
  have h₂ : 0<z := Nat.pos_of_mul_pos_left
    (by rw [←hz];exact hr.trans_le (mult_lower h.left.pos _))
  refine ⟨z,h₂,hz.trans (mul_comm ..),?_⟩
  have h₃ := A211384Adjacent.saturated h.bad h.second h.top h.prior
    (by rw [h.first];exact dvd_mul_left ..) h.left.pos le_rfl h.order.le he
  rw [he,hl,mul_assoc,mult_eq s (r*p),mult_eq r p,hz,mult_eq s r] at h₃
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pos _ hr) (pos _ h.left.pos))
  calc
    _ = a p*(mult s r*a r) := by ring
    _ = _ := h₃.symm
    _ = _ := by ring

theorem factor_descent (h : Aligned n p q l V) (he : V=a l)
    (hl : l=s*r) (hr : r.Prime) (hr' : 3≤r) (hd : r-1∣p-1)
    (ht : H≤ mult s (r*p)) (hx : mult s r<(mult s r).minFac*H) :
    Bad (r*p) ∧ Earlier n := by
  obtain ⟨z,hz,h₀,h₁⟩ := h.divisor_factor he hl hr.pos
  have hs : 0<s := Nat.pos_of_mul_pos_right (hl ▸ h.size)
  have h₂ : z=1 := by
    by_contra! hh
    have h₃ := Nat.minFac_le_of_dvd (show 2≤z by omega)
      (show z∣mult s r by rw [h₁];exact dvd_mul_right ..)
    exact hx.not_ge ((Nat.mul_le_mul h₃ ht).trans_eq h₁.symm)
  exact h.row_descent hr hr' (by rw [hl];exact Nat.le_mul_of_pos_left _ hs) hd
    (by rw [h₀,h₂,one_mul])

theorem prime_factor_descent (h : Aligned n p q l V)
    (hk : (l+1).Prime) (hu : V+1<a (l+1)^2)
    (hl : l=s*r) (hs : 2≤ s) (hr : r.Prime) (hr' : 3≤r) (hd : r-1∣p-1)
    (hx : mult s r<(mult s r).minFac*s ∨ (mult s r).Prime) :
    Bad (r*p) ∧ Earlier n := by
  have h₀ : r≤l := by rw [hl];exact Nat.le_mul_of_pos_left _ (by omega)
  apply h.factor_descent (h.prime_case hk (by omega) hu).1 hl hr hr' hd
    (mult_lower (Nat.mul_pos hr.pos h.left.pos) _)
  rcases hx with hx|hx
  · exact hx
  rw [hx.minFac_eq]
  exact lt_mul_of_one_lt_right hx.pos (by omega)

end Aligned
end A211384Reflect19
#print axioms A211384Reflect19.Aligned.divisor_factor
#print axioms A211384Reflect19.Aligned.factor_descent
#print axioms A211384Reflect19.Aligned.prime_factor_descent
