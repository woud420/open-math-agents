import A211384Track22FiniteGreedyOriginWidePayCapacity

/-!
# Picking one site per observed pattern
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K L S T : Finset Nat} {J : Finset (Finset Nat)} {f : Finset Nat→Nat}

structure OriginPatternMap (K : Finset Nat) (n z x u : Nat)
    (J : Finset (Finset Nat)) (f : Finset Nat→Nat) : Prop where
  subset : J⊆originPayCube K
  tall : ∀ S∈J,z≤f S
  high : ∀ S∈J,u∣multiplier (f S)
  proper : ∀ S∈J,f S<n ∧ f S∣n ∧ ¬f S∣x
  origin : ∀ S∈J,originPattern K x (f S)=S

theorem origin_patterns_map (K : Finset Nat) (n x z u : Nat) :
    ∃ f,OriginPatternMap K n z x u (originPatternSets K n x z u) f := by
  classical
  choose! f hf using fun T (ht : T∈originPatternSets K n x z u)=>(Finset.mem_filter.mp ht).2
  exact ⟨f,Finset.filter_subset ..,fun _ h=>(hf _ h).1,fun _ h=>(hf _ h).2.2.2.2.1,
    fun _ h=>⟨(hf _ h).2.1,(hf _ h).2.2.1,(hf _ h).2.2.2.1⟩,fun _ h=>(hf _ h).2.2.2.2.2⟩

theorem OriginPatternMap.order (o : OriginPatternMap K n z x u J f)
    (hs : S∈J) (ht : T∈J) (hd : f S∣f T) : S⊆T := by
  have h₁ := origin_pattern_mono K x hd
  rwa [o.origin _ hs,o.origin _ ht] at h₁

theorem OriginPatternMap.inj (o : OriginPatternMap K n z x u J f) : Set.InjOn f ↑J :=
  fun _ hs _ ht h=>Finset.Subset.antisymm (o.order hs ht (dvd_of_eq h))
    (o.order ht hs (dvd_of_eq h.symm))

end A211384Rounding
#print axioms A211384Rounding.origin_patterns_map
#print axioms A211384Rounding.OriginPatternMap.order
#print axioms A211384Rounding.OriginPatternMap.inj
