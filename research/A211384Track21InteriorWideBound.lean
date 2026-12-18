import A211384Track21InteriorWideEdge

/-!
# A finite bound on both parameters through width 2500000
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

set_option exponentiation.threshold 3000

theorem wide_both (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) :
    1250000<q-p ∧ ¬2∣l ∧ l≤4000003 ∧
      (1875500≤q-p → (5000010-2*(q-p))*l<40000040) := by
  have hs := odd_width_far h he
  have ho : ¬2∣l := fun hh => ht.not_gt (even_far h he hh)
  have hh : 1875500≤q-p → (5000010-2*(q-p))*l<40000040 := by
    intro hh
    by_contra! hw
    have h₀ := hw.trans (Nat.mul_le_mul_right l (show 5000010-2*(q-p)≤1250000 by omega))
    obtain ⟨j,hj,hj',ha,hd⟩ := odd_round (by decide : 0<5000000) (l*(q-p))
    apply wide_anchor_clash h he (by omega) ho (by decide : 1<5000010)
      (by omega) (ten_extra hh) hj hj' ha
    rw [Nat.sub_mul,mul_comm l 5000010]
    rw [Nat.sub_mul,mul_assoc,mul_comm (q-p) l] at hw
    omega
  refine ⟨hs,ho,?_,hh⟩
  by_cases h₀ : 1875500≤q-p
  · have := (Nat.mul_le_mul_right l (show 10≤5000010-2*(q-p) by omega)).trans_lt (hh h₀)
    omega
  rcases wide_odd_bound h he ht with h₁|h₁
  · have := (Nat.mul_le_mul_right l (show 1249000≤5000000-2*(q-p) by omega)).trans_lt h₁
    omega
  omega

theorem wide_product (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) : n< 40000100000000000000 := by
  obtain ⟨_,_,hl,_⟩ := wide_both h he ht
  have h₀ := Nat.mul_le_mul hl ht
  rw [←h.cofactor.1] at h₀
  have h₁ := Nat.mul_le_mul (show l+1≤4000004 by omega) (show p≤10000007500001 by omega)
  rw [←h.first] at h₁
  omega

end A211384Track20
#print axioms A211384Track20.wide_both
#print axioms A211384Track20.wide_product
