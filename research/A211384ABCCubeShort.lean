import A211384ABCCubeCopy
import A211384BoxStrict

/-!
# No inherited fourth copy at a short endpoint

A short final interval forces the doubling quotient at p−1 to be
smaller than r². Thus the later rounding alternative holds separately
for the fourth, fifth and sixth powers.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Research Finset Filter
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 30000

theorem cube_short :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      a (p^2)-a (p*(p-1)) ≤ a p →
      ∀ q r : ℕ, q.Prime → p+1=2*q → r.Prime → a q=r^3 →
        let E := a q
        let W := a (2*(p-1))/a (p-1)
        large_five p ∨ E^20<(a p)^9 ∨
        W<r^2 ∧
        (∀ k : ℕ, 4≤k → k≤6 →
        ∃ t : ℕ, 3≤ t ∧ t ∣ 2*(p-1) ∧ r^k ∣ a (t*q) ∧
          (∀ j : ℕ, j ∣ 2*(p-1) → j< t → ¬r^k ∣ a (j*q)) ∧
          3 ≤ (modulus (t*q)).factorization r ∧
          (modulus (t*q)).factorization r < k ∧
          k ≤ (modulus (t*q)).factorization r + copies r (t*q) ∧
          (r^(k-(modulus (t*q)).factorization r)-1)*modulus (t*q) ≤ a (t*q-1)) := by
  filter_upwards [cube_copy,covered,eventually_ge_atTop 10000,
    A211384Box.eventual_short A211384Vaughan.prime_cancellation (by decide : 2≤2)]
    with p h₀ h₁ hp₀ hs hp hu hw q r hq hpq hr he E W
  by_cases hm : large_five p
  · exact .inl hm
  right
  by_cases hsize : E^20<(a p)^9
  · exact .inl hsize
  right
  obtain ⟨H,_,_,_,_,h⟩ := (h₁ hp hu).resolve_left hm
  obtain ⟨J,hj,_,hd,_⟩ := hs hp hw
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hy := pos (p-1) (by omega)
  have hX := pos p hp.pos
  have heq : J=H := Nat.eq_of_mul_eq_mul_left hy
    (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hX (hj.symm.trans h.ha)))
  subst J
  let T := a (2*p)/a p
  have ht : a p*T=a (2*p) := Nat.mul_div_cancel' (term_dvd (dvd_mul_left ..))
  have ht' : a (p-1)*W=a (2*(p-1)) := Nat.mul_div_cancel' (term_dvd (dvd_mul_left ..))
  have ht₁ := increasing (show 2*(p-1)<2*p by omega)
  have h₂ : W<2*T := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a (p-1))
    rw [ht',←mul_assoc]
    exact ht₁.trans_le (by rw [←ht];exact Nat.mul_le_mul_right _ (by omega))
  have h₃ : H<E := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 100 ≠ 0)).mp
    have h₃ : ((a p)^9)^5 ≤ (E^20)^5 := Nat.pow_le_pow_left (le_of_not_gt hsize) 5
    rw [←pow_mul,←pow_mul] at h₃
    exact h.gt.trans_le ((Nat.pow_le_pow_right hX (by decide : 35≤9*5)).trans h₃)
  have h₄ : 4≤r := by
    have hl : q ≤ r^3 := (show q ≤ a q from increasing.id_le q).trans he.le
    by_contra! h'
    have := Nat.pow_le_pow_left (show r≤3 by omega) 3
    omega
  have h₅ : W<r^2 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ ≤ (2*T)^2 := Nat.pow_le_pow_left h₂.le 2
      _ = 4*T^2 := by ring
      _ < 4*E := Nat.mul_lt_mul_of_pos_left (hd.trans h₃) (by decide)
      _ ≤ r*r^3 := Nat.mul_le_mul h₄ he.le
      _ = _ := by ring
  refine ⟨h₅,?_⟩
  obtain ⟨_,_,h₆⟩ := ((h₀ hp hu q r hq hpq hr he).resolve_left hm).resolve_left hsize
  have hW := Nat.div_pos (increasing.monotone (by omega : p-1≤2*(p-1))) hy
  intro k hk hk'
  exact (h₆ k hk hk').resolve_left fun h' => h₅.not_ge
    ((Nat.pow_le_pow_right hr.pos (by omega : 2≤k)).trans (Nat.le_of_dvd hW h'))

#print axioms cube_short
end A211384Bridge
