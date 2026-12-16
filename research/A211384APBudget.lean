import A211384APLower

/-!
# A uniform criterion for positive mass on the selected residue classes
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

variable {A z k B N D p q : ℕ} {P M U V : Rows} {C : Twist}

structure Budget (A B N D : ℕ) (P M U V : Rows) : Prop where
  pos : 0<A
  sizeA : 30*A ≤ 10^29
  posN : 0<N
  sizeN : N ≤ 100000
  posD : 0<D
  plus : divides A P
  minus : divides A M
  gain : B*A + size A M ≤ size A P
  cost : 3*coeff P + 3*coeff M + coeff U + coeff V ≤ 10^15
  enough : 5*(N + 1079*(coeff P + coeff U + coeff V)) + D*N ≤ 5*(921*B)*N

private theorem budget_arith {N D B E z t x f : ℝ}
    (hN : 0<N) (hD : 0<D) (hE : 0≤E) (hz : 0≤z)
    (he : 5*(N + 1079*E) + D*N ≤ 5*(921*B)*N)
    (hx : 1000*N*x ≤ 1079*z)
    (hl : 921*B*z ≤ 1000*f + z) (hu : f ≤ D*t + E*x) :
    z ≤ 5000*t := by
  have h₀ := mul_le_mul_of_nonneg_right he hz
  have h₁ := mul_le_mul_of_nonneg_left hl hN.le
  have h₂ := mul_le_mul_of_nonneg_left hu hN.le
  have h₃ := mul_le_mul_of_nonneg_left hx hE
  apply le_of_mul_le_mul_left _ (mul_pos hN hD)
  linarith only [h₀,h₁,h₂,h₃]

theorem Budget.supply (b : Budget A B N D P M U V) (hc : Cert C p q N D P M U V)
    (hχ : ∀ i, |C.value i|≤1) (hp : 0<p) (hq : 0<q)
    (hx : 10^38 ≤ z) (hz : z=30*A*k) :
    (z:ℝ) ≤ 5000*C.target (z/p) (z/q) := by
  have ht : 10^33 ≤ z/N := by
    rw [Nat.le_div_iff_mul_le b.posN]
    have := b.sizeN
    omega
  have hy := A211384SixthBand.upper (x:=(z/N:ℕ)) (by exact_mod_cast ht)
  have hy' := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) N)
  have hn : (N:ℝ)*(z/N:ℕ) ≤ z := by exact_mod_cast Nat.mul_div_le z N
  refine budget_arith (N:=N) (D:=D) (E:=(coeff P + coeff U + coeff V:ℕ))
    (B:=B) (x:=ψ (z/N:ℕ)) (by exact_mod_cast b.posN) (by exact_mod_cast b.posD)
    (by positivity) (by positivity) (by exact_mod_cast b.enough)
    (by linarith only [hy',hn]) (lower C b.pos ((by decide : 10^37 ≤ 10^38).trans hx) hz b.plus b.minus b.gain b.cost)
    (upper hc hχ hp hq b.posN hz b.plus b.minus)

end A211384AP
#print axioms A211384AP.Budget.supply
