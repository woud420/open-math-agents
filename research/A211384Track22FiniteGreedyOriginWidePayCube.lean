import A211384Track22FiniteGreedyOriginWidePayResult

/-!
# All proper nonempty subproducts must be represented by tall multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K S T U : Finset Nat}

def originPayCube (K : Finset Nat) := (K.powerset.erase K).erase ∅

theorem origin_pay_cube_iff :
    S∈originPayCube K ↔ S⊂K ∧ 0<S.card := by
  rw [originPayCube,Finset.mem_erase,Finset.mem_erase,Finset.mem_powerset,
    Finset.card_pos,Finset.nonempty_iff_ne_empty]
  constructor
  · exact fun h=>⟨⟨h.2.2,fun e=>h.2.1 (Finset.Subset.antisymm h.2.2 e)⟩,h.1⟩
  exact fun h=>⟨h.2,fun e=>h.1.2 (e ▸ Finset.Subset.refl _),h.1.1⟩

theorem origin_pay_cube_card (K : Finset Nat) :
    (originPayCube K).card=2^K.card-2 := by
  by_cases he : K=∅
  · subst K;simp [originPayCube]
  have h₁ : ∅∈K.powerset.erase K :=
    Finset.mem_erase.mpr ⟨Ne.symm he,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have h₂ : K∈K.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  rw [originPayCube,Finset.card_erase_of_mem h₁,Finset.card_erase_of_mem h₂,Finset.card_powerset]
  omega

structure OriginCubeMap (K : Finset Nat) (n z x u : Nat) (f : Finset Nat→Nat) : Prop where
  tall : ∀ S∈originPayCube K,z≤f S
  high : ∀ S∈originPayCube K,u∣multiplier (f S)
  support : ∀ S∈originPayCube K,f S∣originFaceIndex x S
  proper : ∀ S∈originPayCube K,f S<n ∧ f S∣n ∧ ¬f S∣x
  detect : ∀ S∈originPayCube K,∀ T⊆K,f S∣originFaceIndex x T → S⊆T

theorem OriginFace.cube_piece (o : OriginFace n x c K) (h : Prior n) (hn : 0<n)
    (hz : 1<z) (hl : n<2^k*z) (hs : S∈originPayCube K)
    (hb : 0<b) (hv : 0<v)
    (hc : a (z-1)*v^k*b≤c)
    (hm : (residual (Q (n/x) x) b).primeFactors.card≤1) :
    ∃ t∈(residual (Q (n/x) x) b).primeFactors,
      ∃ w d,0<w ∧ v<t^w ∧ z≤d ∧ t^w∣multiplier d ∧ d∣originFaceIndex x S ∧
        ∀ T⊆K,d∣originFaceIndex x T → S⊆T := by
  obtain ⟨hs,h₁⟩ := origin_pay_cube_iff.mp hs
  have h₂ := Nat.mul_le_mul_left (S.card-1) hm
  rw [Nat.mul_one] at h₂
  have h₃ := Nat.pow_le_pow_right (Nat.mul_pos (positive (by omega : 0<z-1))
    (Nat.pow_pos (n:=k) hv)) hm
  rw [Nat.pow_one] at h₃
  obtain ⟨t,ht,w,d,hw,hw',hd,h₄,h₅,T,hT,hc',he⟩ := o.sites
    (m:=S.card-1) h hn hz hl hs hb hv (le_trans (Nat.mul_le_mul_right _ h₃) hc) (by omega)
  have h₆ := Finset.eq_of_subset_of_card_le hT (by omega)
  subst T
  exact ⟨t,ht,w,d,hw,hw',hd,h₄,h₅,fun _ h hd' _ hr=>o.separate hs.1 h hr h₅ (he _ hr) hd'⟩

end A211384Rounding
#print axioms A211384Rounding.origin_pay_cube_iff
#print axioms A211384Rounding.origin_pay_cube_card
#print axioms A211384Rounding.OriginFace.cube_piece
