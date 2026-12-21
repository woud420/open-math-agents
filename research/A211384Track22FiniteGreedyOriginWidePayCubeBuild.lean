import A211384Track22FiniteGreedyOriginWidePayCube

/-!
# A single power across the full family of greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K S T : Finset Nat}

theorem OriginFace.cube_build (o : OriginFace n x c K) (h : Prior n) (hn : 0<n)
    (hz : 1<z) (hl : n<2^k*z) (hK : 1<K.card)
    (hb : 0<b) (hv : 0<v)
    (hc : a (z-1)*v^k*b≤c)
    (hm : (residual (Q (n/x) x) b).primeFactors.card≤1) :
    ∃ t∈(residual (Q (n/x) x) b).primeFactors,
      ∃ w f,0<w ∧ v<t^w ∧ OriginCubeMap K n z x (t^w) f := by
  classical
  obtain ⟨S,hS,h₁⟩ := Finset.exists_subset_card_eq (le_of_lt hK)
  have h₂ := origin_pay_cube_iff.mpr (show S⊂K ∧ 0<S.card from
    ⟨⟨hS,fun h=>Nat.not_le_of_gt (by omega : S.card<K.card) (Finset.card_le_card h)⟩,by omega⟩)
  obtain ⟨t,ht,_⟩ := o.cube_piece h hn hz hl h₂ hb hv hc hm
  have ht' := (Nat.mem_primeFactors.mp ht).1
  obtain ⟨w,hw,hw',hw''⟩ := origin_tall_threshold ht' hv
  have h₃ (T : Finset Nat) (hT : T∈originPayCube K) :
      ∃ d,z≤d ∧ t^w∣multiplier d ∧ d∣originFaceIndex x T ∧
        ∀ U⊆K,d∣originFaceIndex x U → T⊆U := by
    obtain ⟨s,hs,i,d,_,hi,hd,h₄,h₅,h₆⟩ := o.cube_piece h hn hz hl hT hb hv hc hm
    have hh := Finset.card_le_one.mp hm _ hs _ ht
    subst s
    have h₇ : w≤ i := by
      by_contra! h
      exact Nat.not_le_of_gt hi (le_trans (Nat.pow_le_pow_right ht'.pos (show i≤w-1 by omega)) hw'')
    exact ⟨d,hd,Nat.dvd_trans (Nat.pow_dvd_pow _ h₇) h₄,h₅,h₆⟩
  choose! f hf using h₃
  refine ⟨t,ht,w,f,hw,hw',fun _ h=>(hf _ h).1,fun _ h=>(hf _ h).2.1,
    fun _ h=>(hf _ h).2.2.1,?_,fun _ h=>(hf _ h).2.2.2⟩
  intro T hT
  obtain ⟨hs,hv⟩ := origin_pay_cube_iff.mp hT
  obtain ⟨_,_,hd,he⟩ := hf _ hT
  refine ⟨lt_of_le_of_lt (Nat.le_of_dvd (o.pos hs.1) hd) (o.strict hn hs),
    Nat.dvd_trans hd (o.dvd hs.1),?_⟩
  intro h
  have hu := Finset.card_le_card (he ∅ (Finset.empty_subset _) (by simpa [originFaceIndex]))
  rw [Finset.card_empty] at hu
  omega

end A211384Rounding
#print axioms A211384Rounding.OriginFace.cube_build
