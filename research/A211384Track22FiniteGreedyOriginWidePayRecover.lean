import A211384Track22FiniteGreedyOriginWidePayPatterns

/-!
# All proper subsets are unions of one pattern per prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K S T : Finset Nat} {f : Nat→Nat}

theorem OriginFace.recover (o : OriginFace n x c K) (h : Prior n) (hn : 0<n)
    (hz : 1<z) (hl : n<2^k*z) (hs : S⊂K)
    (hb : 0<b) (hv : 0<v)
    (hc : (a (z-1)*v^k)^(residual (Q (n/x) x) b).primeFactors.card*b≤c)
    (hf : ∀ t∈(residual (Q (n/x) x) b).primeFactors,0<f t ∧ t^(f t-1)≤v) :
    ∃ F : Nat→Finset Nat,
      (∀ t,F t∈insert ∅ (originPatternSets K n x z (t^(f t)))) ∧
      (residual (Q (n/x) x) b).primeFactors.biUnion F=S := by
  classical
  let D := (residual (Q (n/x) x) b).primeFactors
  let g := fun r t=>(a (originFaceIndex x (S.erase r))).factorization t
  let R := fun t=>S.filter (fun r=>a (z-1)*v^k<
    t^((a (originFaceIndex x S)).factorization t-g r t))
  have h₁ (t : Nat) : ∃ T∈insert ∅ (originPatternSets K n x z (t^(f t))),
      T⊆S ∧ (t∈D → R t⊆T) := by
    by_cases ht : t∈D ∧ (R t).Nonempty
    · have ht' := (Nat.mem_primeFactors.mp ht.1).1
      obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image (R t) (fun j=>g j t) ht.2
      obtain ⟨hr',h₂⟩ := Finset.mem_filter.mp hr
      obtain ⟨hw,hw'⟩ := hf _ ht.1
      obtain ⟨d,hd,h₃,h₄,h₅⟩ := origin_pay_peak ht' hz (o.pos hs.1) (g r t)
        (lt_trans (o.strict hn hs) hl) hw hw' h₂
      have h₆ : ∀ s∈R t,originPattern K x d∈originPatternSets K n x z (t^(f t)) ∧
          s∈originPattern K x d := by
        intro s hs'
        apply o.pattern_piece hn hs h₄ hd h₃ (Finset.mem_filter.mp hs').1
        intro he
        have h₇ := o.pos ((Finset.erase_subset s S).trans hs.1)
        exact Nat.not_le_of_gt h₅ (le_trans (joint_value_dvd (positive (by omega)) (positive h₇)
          (divides he) t) (hmax _ hs'))
      exact ⟨_,Finset.mem_insert_of_mem (h₆ _ hr).1,origin_pattern_subset hs.1 h₄,
        fun _ _ h=>(h₆ _ h).2⟩
    exact ⟨∅,Finset.mem_insert_self ..,Finset.empty_subset _,fun h r hr=>False.elim (ht ⟨h,r,hr⟩)⟩
  choose F hF hs' he using h₁
  refine ⟨F,hF,Finset.Subset.antisymm ?_ ?_⟩
  · intro r hr
    obtain ⟨t,_,h₁⟩ := Finset.mem_biUnion.mp hr
    exact hs' _ h₁
  intro r hr
  obtain ⟨t,ht,h₂⟩ := o.edge_prime h hn hs hr hb
    (Nat.mul_pos (positive (by omega : 0<z-1)) (Nat.pow_pos hv)) hc
  exact Finset.mem_biUnion.mpr ⟨t,ht,he _ ht (Finset.mem_filter.mpr ⟨hr,h₂⟩)⟩

end A211384Rounding
#print axioms A211384Rounding.OriginFace.recover
