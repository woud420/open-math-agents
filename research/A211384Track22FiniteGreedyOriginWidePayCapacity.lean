import A211384Track22FiniteGreedyOriginWidePayRecover

/-!
# Counting proper subsets via their prime patterns
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K S T : Finset Nat} {f : Nat→Nat}

theorem origin_pattern_capacity (K D : Finset Nat) (T : Nat→Finset (Finset Nat))
    (h : ∀ S,S⊂K → ∃ F : Nat→Finset Nat,(∀ t,F t∈T t) ∧ D.biUnion F=S) :
    2^K.card-1≤∏ t∈D,(T t).card := by
  classical
  let L := K.powerset.erase K
  have h₁ (S : ↥L) : S.val⊂K := by
    obtain ⟨he,hs⟩ := Finset.mem_erase.mp S.property
    have h₂ := Finset.mem_powerset.mp hs
    exact ⟨h₂,fun h=>he (Finset.Subset.antisymm h₂ h)⟩
  choose F hF he using fun S : ↥L=>h _ (h₁ S)
  let g : ↥L→((t : ↥D)→↥(T t.val)) := fun S t=>⟨F S t.val,hF _ _⟩
  have h₂ : Function.Injective g := by
    intro S U h
    apply Subtype.ext
    rw [←he S,←he U]
    ext r
    simp only [Finset.mem_biUnion]
    have h₃ (t : Nat) (ht : t∈D) : F S t=F U t :=
      congrArg Subtype.val (congrFun h ⟨t,ht⟩)
    exact ⟨fun ⟨t,ht,hr⟩=>⟨t,ht,(h₃ _ ht) ▸ hr⟩,fun ⟨t,ht,hr⟩=>⟨t,ht,(h₃ _ ht).symm ▸ hr⟩⟩
  have h₃ := Fintype.card_le_of_injective g h₂
  rw [Fintype.card_pi,Fintype.card_coe] at h₃
  have h₄ : L.card=2^K.card-1 := by
    rw [show L=K.powerset.erase K from rfl,Finset.card_erase_of_mem
      (Finset.mem_powerset.mpr (Finset.Subset.refl _)),Finset.card_powerset]
  rw [←h₄,←Finset.prod_coe_sort D (fun t=>(T t).card)]
  simpa only [Fintype.card_coe] using h₃

theorem OriginFace.capacity (o : OriginFace n x c K) (h : Prior n) (hn : 0<n)
    (hz : 1<z) (hl : n<2^k*z)
    (hb : 0<b) (hv : 0<v)
    (hc : (a (z-1)*v^k)^(residual (Q (n/x) x) b).primeFactors.card*b≤c)
    (hf : ∀ t∈(residual (Q (n/x) x) b).primeFactors,0<f t ∧ t^(f t-1)≤v) :
    2^K.card-1≤∏ t∈(residual (Q (n/x) x) b).primeFactors,
      ((originPatternSets K n x z (t^(f t))).card+1) := by
  apply le_trans (origin_pattern_capacity K _ (fun t=>insert ∅
    (originPatternSets K n x z (t^(f t)))) (fun _ hs=>o.recover h hn hz hl hs hb hv hc hf))
  exact Finset.prod_le_prod' (fun _ _=>Finset.card_insert_le ..)

end A211384Rounding
#print axioms A211384Rounding.origin_pattern_capacity
#print axioms A211384Rounding.OriginFace.capacity
