import A211384SuperTripleOffsetBalance

/-!
# Uniform obstructions at all prime pairs for any fixed exponents
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

theorem threshold (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) (ho : p<q)
    (hd : n^2≤d) : n≤2*(d/p) := by
  have h := (indices hp hq ho).2.2.2.1
  by_contra! hn
  exact (hd.trans h).not_gt (Nat.pow_lt_pow_left (by omega) (by decide))

theorem every_exponent (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ p∈d.primeFactors, ∀ q∈d.primeFactors, p<q →
      q^k*left d p q < (2*p)^k*right d p q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (endpoint k)
  filter_upwards [eventually_ge_atTop (N^2)] with d hd p hp q hq ho
  have h := indices hp hq ho
  simpa only [one_mul] using translate (C:=1) (t:=2) (k:=k) hp hq ho
    (by
      rw [one_mul]
      exact hN _ (threshold hp hq ho hd) (2*(d/q)) (by have := h.1;omega)
        (by have := h.2.1;omega))

theorem separated (C k : ℕ) (hv : 0<v) (hu : 2*v<u) :
    ∀ᶠ d : ℕ in atTop, ∀ p∈d.primeFactors, ∀ q∈d.primeFactors, p<q → u*p≤v*q →
      C*q^k*left d p q < p^k*right d p q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform C k hv hu)
  filter_upwards [eventually_ge_atTop (N^2)] with d hd p hp q hq ho h
  obtain ⟨hy,_,_,_,he⟩ := indices hp hq ho
  have hx := Nat.mul_le_mul_right (2*(d/q)) h
  rw [mul_assoc v,←he,mul_left_comm v, mul_comm u p,mul_assoc p] at hx
  have hh := Nat.le_of_mul_le_mul_left hx (Nat.prime_of_mem_primeFactors hp).pos
  simpa only [one_mul] using translate (C:=C) (t:=1) (k:=k) hp hq ho
    (by rw [one_mul];exact hN _ (threshold hp hq ho hd) _ (by omega) hh)

theorem every_base (B : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ p∈d.primeFactors, ∀ q∈d.primeFactors, p<q →
      ∀ i : ℕ, 0< i → 3^i*p≤q → B^i*left d p q < right d p q := by
  filter_upwards [separated 1 B (v:=1) (u:=3) (by decide) (by decide)]
    with d hd p hp q hq ho i hi hi'
  have h : 3*p≤q :=
    (Nat.mul_le_mul_right _ (show 3≤3^i from Nat.le_self_pow (by omega) _)).trans hi'
  have h₀ := hd p hp q hq ho (by omega)
  rw [one_mul] at h₀
  have h₁ : B≤3^B := (Nat.lt_two_pow_self (n:=B)).le.trans (Nat.pow_le_pow_left (by decide) _)
  have h₂ : p^B*B^i ≤ q^B := by
    calc
      _ ≤ p^B*(3^B)^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)
      _ = (3^i*p)^B := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm B,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left hi' _
  exact Nat.lt_of_mul_lt_mul_left (a:=p^B) (by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ h₂).trans_lt h₀)

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.every_exponent
#print axioms SuperGrowth.Triple.Offset.separated
#print axioms SuperGrowth.Triple.Offset.every_base
