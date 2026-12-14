import A211384GreedyProduct

/-!
# A strict product bound for primes dividing opposite sides of a unit step
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem smaller_product {n p q : ℕ} (hu : Bad n) (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 3≤q) (hl : q<p) (hd : q-1∣p-1) (h₁ : p∣n) (h₂ : q∣n-1)
    (h₃ : q*p<n) (hmin : ¬Earlier n) : 2*(a q*a p)≤a (q*p) := by
  have h₄ : (a (n-1)).Coprime (a n) := by rw [hu.2.2.2.2];simp
  have h₅ := (h₄.of_dvd_left (term_dvd h₂)).of_dvd_right (term_dvd h₁)
  obtain ⟨z,hz⟩ := h₅.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right q p))
    (term_dvd (dvd_mul_left p q))
  have h₆ : 0<z := Nat.pos_of_mul_pos_left (by
    rw [←hz];exact pos _ (Nat.mul_pos hq.pos hp.pos))
  have h₇ : z≠1 := by
    intro he
    rw [he,mul_one] at hz
    have h₈ : 1<q*p := by nlinarith
    have h₉ : q<q*p := by nlinarith
    have h₁₀ : ¬(q*p).Prime := fun h =>
      ((Nat.dvd_prime h).mp (dvd_mul_right q p)).elim (by omega) (by omega)
    have h₁₁ : q*p≠25 := by
      intro he'
      have hq₅ := hq.dvd_mul.mp (show q∣5*5 by rw [show 5*5=q*p by omega];exact dvd_mul_right ..)
      have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq₅.elim id id)
      nlinarith
    exact hmin ⟨q*p,h₃,h₈,h₁₀,by nlinarith,h₁₁,product_unit hp hq hq₀ hl hd hz⟩
  rw [hz,mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

theorem square_products {p q : ℕ} (hu : Bad (p^2)) (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 3≤q) (hl : q<p) (hd : q-1∣p-1) (h₂ : q∣p^2-1)
    (hmin : ¬Earlier (p^2)) :
    2*(a q*a p)≤a (q*p) ∧ 2*a q+1≤a (p^2)/a p ∧
      2*a q≤a (p-1)*scale p := by
  have h₀ : q*p<p^2 := by rw [sq];exact Nat.mul_lt_mul_of_pos_right hl hp.pos
  have h₁ := smaller_product hu hp hq hq₀ hl hd (dvd_pow_self _ (by decide)) h₂ h₀ hmin
  have h₃ := OMA.A211384.prime_increment p (by omega) hp
  have h₄ := (scale_eq hp (by omega) hu).2
  have h₅ : a (p^2)=(a (p-1)*scale p+1)*a p := by
    rw [hu.2.2.2.2,h₄,h₃];ring
  have h₆ := h₁.trans_lt (increasing h₀)
  rw [h₅,←mul_assoc] at h₆
  have h₇ := Nat.lt_of_mul_lt_mul_right h₆
  rw [h₅,Nat.mul_div_cancel _ (pos p hp.pos)]
  exact ⟨h₁,by omega,by omega⟩

#print axioms smaller_product
#print axioms square_products
end A211384Greedy
