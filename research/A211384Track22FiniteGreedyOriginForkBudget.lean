import A211384Track22FiniteGreedyOriginFork

/-!
# Pricing rows outside the union of hot grids by their own credits
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l f e : Finset Nat} {D C : Nat → Nat}

theorem origin_ratio_add (h : OriginRatio D C l b) (hh : ∀ i∈f,0<C i) (hh' : ∀ i∈f,0<D i)
    (hd : l⊆f) (he : e⊆f) (hc : 0<c)
    (ho : ∀ i∈e,i∉l → D i≤c*C i)
    (hv : ∏ i∈f \ e,D i≤w) : OriginRatio D C f (w*c^e.card*b) := by
  have hs := Finset.sdiff_subset (s:=e) (t:=l)
  have hu := Finset.union_subset (Finset.Subset.trans hs he) hd
  have h₁ : f \ ((e \ l) ∪ l)⊆f \ e := by
    intro i hi
    obtain ⟨hi,hv⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨hi,fun h=>hv (Finset.mem_union.mpr (by
      by_cases he : i∈l
      · exact .inr he
      exact .inl (Finset.mem_sdiff.mpr ⟨h,he⟩)))⟩
  have hf := Finset.prod_le_prod' (s:=e \ l) (fun i hi=>
    ho i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)
  rw [Finset.prod_mul_distrib,Finset.prod_const] at hf
  have hm := Nat.pow_le_pow_right hc (Finset.card_le_card hs)
  have h₂ := Nat.le_of_dvd (Finset.prod_pos hh) (Finset.prod_dvd_prod_of_subset _ _ _ hu)
  have h₃ : Disjoint (e \ l) l := Finset.disjoint_left.mpr fun _ hi=>(Finset.mem_sdiff.mp hi).2
  have hx := Nat.le_of_dvd (Finset.prod_pos fun _ hi=>hh' _ (Finset.mem_sdiff.mp hi).1) (Finset.prod_dvd_prod_of_subset _ _ D h₁)
  rw [Finset.prod_union h₃] at h₂
  unfold OriginRatio
  rw [←Finset.prod_sdiff hu,Finset.prod_union h₃]
  apply le_trans (Nat.mul_le_mul (le_trans hx hv) (Nat.mul_le_mul hf h))
  rw [show w*(c^(e \ l).card*(∏ i∈e \ l,C i)*(b*(∏ i∈l,C i)))=
    w*c^(e \ l).card*b*((∏ i∈e \ l,C i)*(∏ i∈l,C i)) by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)) h₂

theorem origin_spread_debits (hp : IsPrime p) (hz : 0<z) (hb : 0<b)
    (hk : k≤m) (ho : z.primeFactors.card≤s)
    (hr : OriginRatio (faceDebit p p z) (faceCredit p p z) (originSpread p z k b m) w) :
    faceDebits p p z z≤originPurse p z 1 k*b^((k.log2+1)^s)*w*faceCredits p p z z := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hv := fun i (hi : i∈facePrefix z z)=>((face_mem hz).mp hi).1.1
  have hu := Nat.le_of_dvd (origin_purse_pos hp' hz _ _) (origin_face_outside hp' hz p k)
  have hl : originSpread p z k b m⊆facePrefix z z := by
    intro j hj
    obtain ⟨i,hi,hj⟩ := Finset.mem_biUnion.mp hj
    have hh := (origin_spread_row hp hz hb hi hj).1
    exact (face_mem hz).mpr ⟨hh,hh.2.1⟩
  have h₁ := origin_ratio_add hr
    (fun i hi=>face_credit_pos hp' hp' (hv i hi)) (fun i hi=>face_debit_pos hp' (hv i hi))
    hl (origin_face_grid_sub hz k) hb (fun i hi he=>Nat.le_of_not_lt
      (fun h=>he (origin_hot_spread hp hz hb hk (Finset.mem_filter.mpr ⟨hi,h⟩)))) hu
  exact le_trans h₁ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (origin_layer_count hz ho k)))))

end A211384Rounding
#print axioms A211384Rounding.origin_spread_debits
