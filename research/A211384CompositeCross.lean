import A211384CompositeOptions

/-!
# Crossing the large Pell option for mixed products

Let X=Y+1 and F=4Y+1. The larger candidate for a(q) is XF.
Its predecessor is Y(F+4). Writing q−1=m(p−1), the value at
p(q−1) is a multiple of X Y(F+4) as well as of a(mp)=X(F+r).
The upper bound a(pq)=XF² leaves room for at most three copies
of X Y(F+4). Reducing modulo F+r therefore forces a large jump
unless r=4.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter

set_option maxHeartbeats 1900000

variable {p q m r Y X F c : ℕ}

theorem crossing_pell (hx : X=Y+1) (hy : 10 ≤ Y) (hf : F=4*Y+1)
    (hm : q-1=m*(p-1)) (hm' : 2 ≤ m) (hp₃ : 3 ≤ p)
    (hX : a p=X) (hq : q.Prime) (hZ : a q=X*F)
    (hA : a (p*q)=X*F^2) :
    ∃ c r : ℕ, 0 < c ∧ c≤3 ∧ 0 < r ∧
      a (p*(q-1))=X*(Y*(F+4)*c) ∧ a (m*p)=X*(F+r) ∧
      F+r∣Y*(F+4)*c ∧ (r=4 ∨ F+r≤3*(r+1)^2) := by
  have h₀ := Nat.mul_le_mul_right (p-1) hm'
  have hq₃ : 3≤q := by omega
  have h₁ := OMA.A211384.prime_increment q hq₃ hq
  have h₂ : X*F=Y*(F+4)+1 := by rw [hx,hf];ring
  have h₃ : a (q-1)=Y*(F+4) := by omega
  have hcp : X.Coprime (Y*(F+4)) := by
    rw [←h₃]
    exact disjoint_terms h₁ (dvd_refl q) (dvd_refl _) |>.of_dvd_left
      (show X∣a q by rw [hZ];exact dvd_mul_right ..)
  have hX₀ : 0<X := by omega
  have h₄ := term_dvd (dvd_mul_right p (q-1))
  have h₅ := term_dvd (dvd_mul_left (q-1) p)
  rw [hX] at h₄
  rw [h₃] at h₅
  obtain ⟨c,hc⟩ := hcp.mul_dvd_of_dvd_of_dvd h₄ h₅
  rw [mul_assoc] at hc
  have hC := pos _ (show 0 < p*(q-1) by
    exact Nat.mul_pos (by omega) (by omega))
  have hc₀ : 0 < c := Nat.pos_of_mul_pos_left (show 0<X*(Y*(F+4))*c by
    rw [mul_assoc,←hc];exact hC)
  have hc' : c≤3 := by
    have hi := increasing (Nat.mul_lt_mul_of_pos_left (show q-1<q by omega)
      (show 0 < p by omega))
    rw [hc,hA] at hi
    have h₆ := Nat.lt_of_mul_lt_mul_left hi
    by_contra! h
    have h₇ := Nat.mul_le_mul_left (Y*(F+4)) (by omega : 4≤c)
    rw [hf] at h₆ h₇
    nlinarith only [hy,h₆,h₇]
  have hm₀ : m*p=m*(p-1)+m := by
    rw [Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_right m (show 0 < p by omega)
    omega
  obtain ⟨k,hk⟩ := term_dvd (dvd_mul_left p m)
  rw [hX] at hk
  have h₆ := increasing (show q < m*p by omega)
  rw [hZ,hk] at h₆
  have h₇ := Nat.lt_of_mul_lt_mul_left h₆
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h₇.le
  have hr₀ : 0 < r := by omega
  rw [hr] at hk
  have h₈ : F+r∣Y*(F+4)*c := by
    apply Nat.dvd_of_mul_dvd_mul_left hX₀
    rw [←hc,←hk]
    apply term_dvd
    rw [hm,mul_comm m p]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_right ..)
  refine ⟨c,r,hc₀,hc',hr₀,hc,hk,h₈,?_⟩
  have h₉ : F+r∣(F-1)*(F+4)*c := by
    rw [hf,Nat.add_sub_cancel,show 4*Y*(4*Y+1+4)*c=4*(Y*(F+4)*c) by rw [hf];ring]
    rw [←hf]
    exact dvd_mul_of_dvd_right h₈ _
  have h₁₀ : (F-1)*(F+4)*c+(r+1)*4*c+(F+r)*(r+1)*c=
      (F+r)*(F+4)*c+r*(r+1)*c := by
    rw [hf,Nat.add_sub_cancel]
    ring
  have h₁₁ : F+r∣(F+r)*(r+1)*c := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have h₁₂ : F+r∣(F+r)*(F+4)*c := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have h₁₃ : (r+1)*4*c ≡ r*(r+1)*c [MOD F+r] := by
    have h₁₄ := (h₉.modEq_zero_nat.add_right ((r+1)*4*c)).add h₁₁.modEq_zero_nat
    rw [h₁₀,zero_add,add_zero] at h₁₄
    exact h₁₄.symm.trans (by simpa using h₁₂.modEq_zero_nat.add_right (r*(r+1)*c))
  by_cases hh : r=4
  · exact Or.inl hh
  right
  by_contra! h
  have h₁₄ : (r+1)*4*c < F+r := by
    rcases lt_or_ge r 3 with h'|h'
    · have h₁₄ := Nat.mul_le_mul (show (r+1)*4≤12 by omega) hc'
      omega
    refine lt_of_le_of_lt ?_ h
    rw [mul_comm 3,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hc'
  have h₁₅ : r*(r+1)*c<F+r := by
    apply lt_of_le_of_lt _ h
    rw [mul_comm 3,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hc'
  have h₁₆ := h₁₃.eq_of_lt_of_lt h₁₄ h₁₅
  rw [mul_comm r] at h₁₆
  exact hh (Nat.eq_of_mul_eq_mul_left (by omega : 0 < r+1)
    (Nat.eq_of_mul_eq_mul_right hc₀ h₁₆.symm))

end A211384Composite

#print axioms A211384Composite.crossing_pell
