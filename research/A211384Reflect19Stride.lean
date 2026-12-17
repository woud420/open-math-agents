import A211384GreedyMixedTriple

/-!
# Quotients on the final stride of an aligned prime

Suppose p is an odd prime, n = p b is bad, and p−1 divides n−1.
The row Q_p(b−1) is at least X = a(p). Its excess over X is
controlled by the overlap of X and a(b−1).
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T : ℕ}

theorem stride_lower (h : Bad (p*b)) (hp : p.Prime) (hp' : 3 ≤ p)
    (hb : p < b) (ha : p-1 ∣ p*b-1) :
    a (p-1)*a b < a (p*(b-1)) ∧ a p ≤ mult p (b-1) := by
  have hc : (a (p-1)).Coprime (a b) := by
    have h₀ : (a (p*b-1)).Coprime (a (p*b)) := by rw [h.2.2.2.2];simp
    exact (h₀.of_dvd_left (term_dvd ha)).of_dvd_right (term_dvd (dvd_mul_left ..))
  have h₁ := Nat.le_of_dvd (pos _ (Nat.mul_pos (show 0<p-1 by omega) (show 0<b by omega)))
    (hc.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  have h₂ := increasing (show (p-1)*b < p*(b-1) by
    have := Nat.le_mul_of_pos_left b hp.pos
    rw [Nat.sub_mul,one_mul,Nat.mul_sub,mul_one]
    omega)
  have h₃ := h₁.trans_lt h₂
  refine ⟨h₃,?_⟩
  rw [OMA.A211384.prime_increment _ hp' hp]
  have h₄ := Nat.mul_le_mul_left (a (p-1)) (increasing.monotone (Nat.sub_le b 1))
  rw [mult_eq] at h₃
  exact Nat.lt_of_mul_lt_mul_right (h₄.trans_lt h₃)

theorem stride_overlap (h : Bad (p*b)) (hp : p.Prime) (hp' : 3 ≤ p)
    (hb : p < b) (ha : p-1 ∣ p*b-1) :
    (mult p (b-1)=a p ∧ a p*(a b-a (b-1)) < a b) ∨
      (a p < mult p (b-1) ∧
        a (b-1) < Nat.gcd (a p) (a (b-1)) * (mult b p-a (b-1))) := by
  obtain ⟨hl,hw⟩ := stride_lower h hp hp' hb ha
  have hx := pos _ hp.pos
  have hy := pos b (by omega)
  rcases hw.eq_or_lt with he | he
  · refine Or.inl ⟨he.symm,?_⟩
    rw [mult_eq,←he,OMA.A211384.prime_increment _ hp' hp,add_mul,one_mul] at hl
    rw [Nat.mul_sub,OMA.A211384.prime_increment _ hp' hp,add_mul,one_mul,add_mul,one_mul]
    omega
  refine Or.inr ⟨he,?_⟩
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le he.le
  have hi₀ : 0 < i := by omega
  have hg := Nat.gcd_pos_of_pos_left (a (b-1)) hx
  have h₀ : a p ∣ i*a (b-1) := by
    have hh := term_dvd (dvd_mul_right p (b-1))
    rw [mult_eq,hi,add_mul,Nat.dvd_add_right (dvd_mul_right ..)] at hh
    exact hh
  have h₁ : a p ≤ Nat.gcd (a p) (a (b-1))*i := by
    have hh := Nat.dvd_gcd (dvd_mul_right (a p) i) (show a p ∣ a (b-1)*i by rwa [mul_comm])
    rw [Nat.gcd_mul_right] at hh
    exact Nat.le_of_dvd (Nat.mul_pos hg hi₀) hh
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_left (show b-1<b by omega) hp.pos)
  rw [mult_eq p (b-1),hi,add_mul,mul_comm p b,mult_eq,mul_comm (mult b p)] at h₂
  have h₃ : i*a (b-1) < a p*(mult b p-a (b-1)) := by rw [Nat.mul_sub];omega
  apply Nat.lt_of_mul_lt_mul_left (a:=a p)
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ h₁
    _ = Nat.gcd (a p) (a (b-1))*(i*a (b-1)) := by rw [mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_left h₃ hg
    _ = _ := by rw [mul_left_comm]

end A211384Reflect19
#print axioms A211384Reflect19.stride_overlap
