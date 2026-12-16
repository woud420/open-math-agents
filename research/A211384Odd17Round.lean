import A211384Odd17Span

/-!
# Uniform transfer from one finite interval of tripling quotients
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Odd17
open A211384GrowthTriple A211384Short.Triple
variable {p q r n m x y z t k u v d N G C B : ℕ}

theorem rounded (he : ¬Decrease N) (hl : 301*u≤100*v) (hv : v<N)
    (h₀ : 400≤t) (hu : t≤u) (hs : ∀ i, t ≤ i → i ≤ 2*t → 2^B < mult 3 i) :
    2^B*a u < a v := by
  let k := u/t
  let m := u/k + 1
  have hk : 0<k := Nat.div_pos hu (by omega)
  have ht : t*k≤u := Nat.mul_div_le _ _
  have hz : u<k*m := Nat.lt_mul_div_succ _ hk
  have hb : k*m≤u+k := by
    unfold m
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  have h₁ : t ≤ m := by rw [mul_comm] at ht;exact (Nat.lt_of_mul_lt_mul_left (ht.trans_lt hz)).le
  have h₂ : m≤2*t := by
    have hw : u<t*(k+1) := Nat.lt_mul_div_succ _ (by omega)
    have hh : t*(k+1)≤2*t*k := by
      rw [mul_add,mul_one, mul_assoc]
      have := Nat.le_mul_of_pos_right t hk
      omega
    have hm : u/k < 2*t := (Nat.div_lt_iff_lt_mul hk).mpr (hw.trans_le hh)
    exact hm
  have h₃ : 400*k≤u := (Nat.mul_le_mul_right _ h₀).trans ht
  have h₄ := place (show 0<u by omega) (show 1 < m by omega) he hv hz.le
    (by omega : 3*(k*m)<v)
  exact (Nat.mul_le_mul_right _ (hs m h₁ h₂).le).trans_lt h₄

private theorem test (hx : 0<x) (hl : x≤t) (hu : t≤y) (hh : 3*x≤2500000)
    (hy : y≤2500000) (ht : 2^B*table5 y < table5 (3*x)) : 2^B < mult 3 t := by
  rw [table_eq y (by omega) hy,table_eq (3*x) (by omega) hh] at ht
  apply Nat.lt_of_mul_lt_mul_right (a:=a t)
  rw [←mult_eq]
  exact (Nat.mul_le_mul_left _ (increasing.monotone hu)).trans_lt
    (ht.trans_le (increasing.monotone (Nat.mul_le_mul_left _ hl)))

theorem triple_seed (h : 400000≤t) (ht : t≤800000) : 2^420 < mult 3 t := by
  by_cases h₁ : t≤463319
  · exact test (by decide) h h₁ (by decide) (by decide) (by decide +kernel)
  by_cases h₂ : t≤532265
  · exact test (by decide : 0<463320) (by omega) h₂ (by decide) (by decide) (by decide +kernel)
  by_cases h₃ : t≤648209
  · exact test (by decide : 0<532266) (by omega) h₃ (by decide) (by decide) (by decide +kernel)
  exact test (by decide : 0<648210) (by omega) ht (by decide) (by decide) (by decide +kernel)

end Odd17

end A211384Short
#print axioms A211384Short.Odd17.rounded
#print axioms A211384Short.Odd17.triple_seed
