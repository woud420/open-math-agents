import A211384CompositeLongJump

/-!
# A large intermediate jump in a short interval

For m≥2 and q=m(p−1)+1, write X=a(p), Y=X−1 and F=4Y+1.
In the large mixed Pell case a(q)=XF and a(pq)=XF², the total
increment across the m indices after q is at least Y^(4/3)/7.
When m shares any factor with 6(p−1), the larger exponent 3/2
holds already before the last index. For large p, m ≤ p and any
fixed D, at least one step in the interval is greater than p^D X.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2100000
variable {p q m D n k B : ℕ}

theorem interval_step (_hk : 0 < k) (hb : B*k < a (n+k)-a n) :
    ∃ i, n < i ∧ i ≤ n+k ∧ B < a i-a (i-1) := by
  by_contra! h
  suffices ∀ j, j ≤ k → a (n+j) ≤ a n+B*j by
    have := this k le_rfl
    omega
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hi := h (n+j+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hi
    rw [←add_assoc,mul_add,mul_one]
    have := ih (by omega)
    omega

theorem interval_gap (hp : p.Prime) (hp₀ : 101 ≤ p)
    (hq : q.Prime) (hm : q-1=m*(p-1)) (hm' : 2 ≤ m)
    (hZ : a q=a p*(4*a (p-1)+1))
    (hA : a (p*q)=a p*(4*a (p-1)+1)^2)
    (hu : a (p*q)=a (p*q-1)+1) :
    a (p-1)^4 ≤ 250*(a (q+m)-a q)^3 := by
  have h₀ : q+m=m*p+1 := by
    rw [Nat.mul_sub,mul_one] at hm
    have := hq.pos
    have := Nat.le_mul_of_pos_right m hp.pos
    omega
  rw [h₀]
  rcases long_gap hp hp₀ hq hm hm' hZ hA hu with h|⟨_,_,h⟩
  · have h₁ := increasing (show m*p < m*p+1 by omega)
    let T := a (m*p+1)-a q
    have h₂ : a (p-1)^3 ≤ 3*T^2 := h.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by unfold T;omega) 2))
    have h₃ := Nat.pow_le_pow_left h₂ 3
    have hy := pos _ (show 0 < p-1 by omega)
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    apply le_trans _ (show (3*T^2)^3 ≤ (250*T^3)^2 by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul]
      exact Nat.mul_le_mul_right _ (by decide))
    rw [←pow_mul]
    rw [←pow_mul] at h₃
    exact (Nat.pow_le_pow_right hy (by decide)).trans h₃
  have h₁ := increasing (show q < m*p by omega)
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))

theorem large_intermediate (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ q m : ℕ, q.Prime → q-1=m*(p-1) →
      2 ≤ m → m ≤ p → a q=a p*(4*a (p-1)+1) →
      a (p*q)=a p*(4*a (p-1)+1)^2 → a (p*q)=a (p*q-1)+1 →
      ∃ i, q < i ∧ i ≤ q+m ∧ p^D*a p < a i-a (i-1) ∧ ¬ i.Prime ∧
        p^D*a p < i.properDivisors.lcm a := by
  filter_upwards [SuperGrowth.superpolynomial ((D+1)*3+1),eventually_ge_atTop 2001]
    with p h hp₀ hp q m hq hm hm' hmp hZ hA hu
  have h₀ := interval_gap hp (by omega) hq hm hm' hZ hA hu
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hy := pos _ (show 0 < p-1 by omega)
  have h₁ : 2000*(p^(D+1))^3 < a (p-1) := by
    rw [pow_succ, pow_mul] at h
    have h₂ := Nat.mul_lt_mul_of_pos_left hp₀ (pow_pos (pow_pos hp.pos (D+1)) 3)
    rw [mul_comm 2000]
    omega
  have h₂ : p^D*a p*m < a (q+m)-a q := by
    by_contra! h₂
    have h₃ : a (q+m)-a q ≤ p^(D+1)*(2*a (p-1)) := by
      rw [pow_succ,mul_right_comm]
      exact h₂.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hmp)
    have h₄ := h₀.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ 3))
    have h₅ := Nat.mul_lt_mul_of_pos_right h₁ (pow_pos hy 3)
    rw [mul_pow,mul_pow] at h₄
    nlinarith only [h₄,h₅]
  obtain ⟨i,hi,hi',hi₀⟩ := interval_step (by omega) h₂
  have hi₃ : 3 ≤ i := by have := hq.two_le;omega
  have h₃ : 0 < p^D*a p := Nat.mul_pos (pow_pos hp.pos _) (pos p hp.pos)
  refine ⟨i,hi,hi',hi₀,?_,?_⟩
  · intro hp'
    rw [OMA.A211384.prime_increment _ hi₃ hp',Nat.add_sub_cancel_left] at hi₀
    omega
  have he := recurrence i hi₃
  rw [add_mul,one_mul] at he
  have h₄ := Nat.div_mul_le_self (a (i-1)) (i.properDivisors.lcm a)
  omega

end A211384Composite

#print axioms A211384Composite.large_intermediate
