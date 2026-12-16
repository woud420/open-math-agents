import A211384APCount

/-!
# A certified supply of primes in the specified open interval and residue classes
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

variable {A B N D p q m : ℕ} {P M U V : Rows} {C : Twist}

theorem many (b : Budget A B N D P M U V) (hc : Cert C p q N D P M U V)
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
#print axioms A211384AP.many
