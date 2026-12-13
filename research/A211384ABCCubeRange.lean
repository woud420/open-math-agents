import A211384ABCCubeShort
import A211384BoxConclusion

/-!
# The fifth and sixth copies require a growing multiple of q

If a(tq) contains the fifth copy then so does a(2tq). The latter
inherits exactly three copies from a(p+1). Its quotient must be at
least r², contradicting the short endpoint bound for 2t ≤ k(p).
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Research Finset Filter
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 30000

open A211384Box A211384Vaughan in
theorem cube_range :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      a (p^2)-a (p*(p-1)) ≤ a p →
      ∀ q r : ℕ, q.Prime → p+1=2*q → r.Prime → a q=r^3 →
        large_five p ∨ (a q)^20<(a p)^9 ∨
        (∀ t : ℕ, 0<t → r^5 ∣ a (t*q) → p < (8*t)^400) := by
  filter_upwards [cube_copy,covered,eventually_ge_atTop 10000,
    variable_four A211384Vaughan.uniform,k_large,scale_pos]
    with p h₀ h₁ hp₀ hs hk hscale hp hu hw q r hq hpq hr he
  by_cases hm : large_five p
  · exact .inl hm
  right
  by_cases hsize : (a q)^20<(a p)^9
  · exact .inl hsize
  right
  obtain ⟨hv,_,_⟩ := ((h₀ hp hu q r hq hpq hr he).resolve_left hm).resolve_left hsize
  obtain ⟨H,_,_,_,_,h⟩ := (h₁ hp hu).resolve_left hm
  obtain ⟨b,c,d,e,hbox⟩ := hs
  have hd := (A211384Box.short hk.1 hk.2 hbox hw h.ha hp).2
  have hX := pos p hp.pos
  have h₃ : H<a q := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 100 ≠ 0)).mp
    have h₃ := Nat.pow_le_pow_left (le_of_not_gt hsize) 5
    rw [←pow_mul,←pow_mul] at h₃
    exact h.gt.trans_le ((Nat.pow_le_pow_right hX (by decide : 35≤9*5)).trans h₃)
  intro t ht hdv
  have ht₂ : 0 < k p := by have := hk.1;omega
  have hx : p ≤ (4*k p)^400 := by exact_mod_cast k_upper ht₂ hscale
  apply hx.trans_lt
  apply Nat.pow_lt_pow_left _ (by decide : 400 ≠ 0)
  by_contra! hh
  have hle : 2*t ≤ k p := by omega
  let n := t*(p+1)
  have hn : n=2*(t*q) := by unfold n;rw [hpq];ring
  have hn₀ : 0<n := Nat.mul_pos ht (Nat.succ_pos p)
  have hv' : r^5∣a n := hdv.trans (term_dvd (by rw [hn];exact dvd_mul_left ..))
  obtain ⟨z,hz⟩ := term_dvd (show p+1∣n from dvd_mul_left ..)
  have hz₀ : 0<z := Nat.pos_of_mul_pos_left (show 0<a (p+1)*z by rw [←hz];exact pos n hn₀)
  have hz₂ := (hr.pow_dvd_iff_le_factorization (pos _ hn₀).ne').mp hv'
  rw [hz,Nat.factorization_mul (pos _ (Nat.succ_pos p)).ne' hz₀.ne',Finsupp.add_apply,hv] at hz₂
  have hz' : r^2 ≤ z := Nat.le_of_dvd hz₀
    ((hr.pow_dvd_iff_le_factorization hz₀.ne').mpr (by omega))
  have hn₁ : n≤k p*p := by
    calc
      _ ≤ t*(2*p) := Nat.mul_le_mul_left t (by omega)
      _ = 2*t*p := by ring
      _ ≤ _ := Nat.mul_le_mul_right p hle
  have ht₁ : z ≤ a (k p*p)/a p := by
    apply (Nat.le_div_iff_mul_le hX).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right z (increasing.monotone (Nat.le_succ p))).trans
      (hz.ge.trans (increasing.monotone hn₁))
  have h₄ := (Nat.pow_le_pow_left (hz'.trans ht₁) 2).trans_lt (hd.trans h₃)
  rw [he,←pow_mul] at h₄
  exact h₄.not_ge (Nat.pow_le_pow_right hr.pos (by decide : 3≤2*2))

#print axioms cube_range
end A211384Bridge
