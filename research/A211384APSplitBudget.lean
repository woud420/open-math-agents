import A211384APSplitUpper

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

structure SplitBudget (A B N D : ℕ) (P M U V : Rows) : Prop where
  pos : 0<A
  sizeA : 30*A ≤ 10^29
  posN : 0<N
  sizeN : N ≤ 100000
  posD : 0<D
  plus : divides A P
  minus : divides A M
  gain : B*A + size A M ≤ size A P
  cost : 3*coeff P + 3*coeff M + coeff U + coeff V ≤ 10^15
  enough : 5*(N + 1079*(coeff P + max (coeff U) (coeff V))) + D*N ≤ 5*(921*B)*N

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

theorem SplitBudget.supply (b : SplitBudget A B N D P M U V) (hc : Cert C p q N D P M U V)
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
  refine budget_arith (N:=N) (D:=D) (E:=(coeff P + max (coeff U) (coeff V):ℕ))
    (B:=B) (x:=ψ (z/N:ℕ)) (by exact_mod_cast b.posN) (by exact_mod_cast b.posD)
    (by positivity) (by positivity) (by exact_mod_cast b.enough)
    (by linarith only [hy',hn]) (lower C b.pos ((by decide : 10^37 ≤ 10^38).trans hx) hz b.plus b.minus b.gain b.cost)
    (splitUpper hc hχ hp hq b.posN hz b.plus b.minus)

variable {m : ℕ}

theorem splitMany (b : SplitBudget A B N D P M U V) (hc : Cert C p q N D P M U V)
    (hχ : ∀ i, |C.value i| ≤ 1) (hp : 2 ≤ p) (hq : 0 < q) (hm : 2^127 ≤ m) :
    ∃ f : Fin 100001 ↪o ℕ, ∀ i, (f i).Prime ∧ m < f i ∧ q*f i < p*m ∧ C.value (f i) ≠ 1 := by
  let k := p*m / (30*A)
  let z := 30*A*k
  let u := z/q
  have hp₀ : 0 < p := by omega
  have hA := b.pos
  have hA' := b.sizeA
  have hz : z ≤ p*m := Nat.mul_div_le _ _
  have hr : p*m ≤ z + 10^29 := by
    have := Nat.mod_add_div (p*m) (30*A)
    have := Nat.mod_lt (p*m) (show 0 < 30*A by omega)
    unfold z k
    omega
  have hmz : m ≤ z := by
    have := Nat.mul_le_mul_right m hp
    norm_num at hm
    omega
  have hz₀ : 10^38 ≤ z := (by norm_num : 10^38 ≤ (2:ℕ)^127).trans (hm.trans hmz)
  have hr' : m-z/p ≤ 10^29 := by
    by_contra! he
    have h : z/p + 1 + 10^29 ≤ m := by omega
    have h₀ := Nat.mul_le_mul_left p h
    rw [mul_add] at h₀
    have h₁ := Nat.mul_le_mul_right (10^29) hp
    have h₂ := (Nat.div_lt_iff_lt_mul hp₀).mp (show z/p < z/p + 1 by omega)
    rw [mul_comm] at h₂
    omega
  let S := C.selected m u
  have h₀ : 100001 < S.card := card_selected hχ hz₀ (Nat.div_le_self _ _) hmz hr'
    (b.supply hc hχ hp₀ hq hz₀ (k:=k) rfl)
  have h : 100001 ≤ (S.erase u).card := by rw [card_erase_eq_ite];split <;> omega
  refine ⟨(S.erase u).orderEmbOfCardLe h,?_⟩
  intro i
  let y := (S.erase u).orderEmbOfCardLe h i
  change y.Prime ∧ m < y ∧ q*y < p*m ∧ C.value y ≠ 1
  obtain ⟨he,hy⟩ := mem_erase.mp ((S.erase u).orderEmbOfCardLe_mem h i)
  unfold S Twist.selected at hy
  obtain ⟨⟨hl,hu⟩,hy₀,hy₁⟩ := (mem_filter.mp hy).imp_left mem_Ioc.mp
  change y ≠ u at he
  change y ≤ u at hu
  have hl' : y+1 ≤ u := by omega
  have h₂ := (Nat.le_div_iff_mul_le hq).mp hl'
  rw [add_mul,one_mul,mul_comm y q] at h₂
  exact ⟨hy₀,hl,by omega,hy₁⟩

end A211384AP
#print axioms A211384AP.SplitBudget.supply
#print axioms A211384AP.splitMany
