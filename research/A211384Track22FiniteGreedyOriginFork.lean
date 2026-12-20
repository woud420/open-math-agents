import A211384Track22FiniteGreedyOriginRetainConclusion

/-!
# Maximal rows where the debit is much larger than the credit
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originHot (p z k b : Nat) := (originLayer z k).filter
  (fun i=>b*faceCredit p p z i<faceDebit p p z i)

def originTips (p z k b : Nat) := originMaxima (originHot p z k b)

theorem origin_hot_row (hp : 0<p) (hz : 0<z) (hb : 0<b)
    (hi : i∈originHot p z k b) :
    CornerIndex z i ∧ ¬p∣z/i ∧ b*faceCredit p p z i<faceDebit p p z i := by
  obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hi
  have hv := origin_layer_row hz hi
  have he := lt_of_le_of_lt (Nat.mul_pos hb (face_credit_pos hp hp hv.1)) hd
  refine ⟨hv,?_,hd⟩
  intro h
  apply origin_face_distinct hp hp hv.1 he
  rw [Nat.mul_assoc]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans (Nat.mul_dvd_mul_right h _)
    (dvd_of_eq hv.complement.2.2))

theorem origin_tip_apart (hi : i∈originTips p z k b) (hj : j∈originTips p z k b)
    (hh : i≠j) : ¬i∣j ∧ ¬j∣i := by
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hv⟩ := Finset.mem_filter.mp hj
  exact ⟨fun h=>hh (he _ hj h),fun h=>hh.symm (hv _ hi h)⟩

theorem origin_tip_count (hz : 0<z) (ho : z.primeFactors.card≤s) (p k b : Nat) :
    (originTips p z k b).card≤(k.log2+1)^s :=
  le_trans (Finset.card_filter_le ..)
    (le_trans (Finset.card_filter_le ..) (origin_layer_count hz ho k))

def originSpread (p z k b m : Nat) :=
  (originTips p z k b).biUnion (fun i=>originLocal p i m)

theorem origin_spread_row (hp : IsPrime p) (hz : 0<z) (hb : 0<b)
    (hi : i∈originTips p z k b) (hj : j∈originLocal p i m) :
    CornerIndex z j ∧ ¬p∣z/j := by
  obtain ⟨hi,he,_⟩ := origin_hot_row (Nat.zero_lt_of_lt hp.large) hz hb (Finset.mem_filter.mp hi).1
  have hv := origin_local_sub hp.large hi.1 _ hj
  have hx := ((origin_rows_iff hi.1).mp hv).1
  have hu := (origin_rows_iff hz).mp (origin_rows_child hz hi.2.2 he hp hv)
  exact ⟨⟨origin_rows_pos hv,lt_of_le_of_lt (Nat.le_of_dvd hi.1 hx) hi.2.1,hu.1⟩,hu.2⟩

theorem origin_hot_spread (hp : IsPrime p) (hz : 0<z) (hb : 0<b)
    (hk : k≤m) : originHot p z k b ⊆ originSpread p z k b m := by
  intro j hj
  have hl := fun i (hi : i∈originHot p z k b)=> (origin_layer_row hz (Finset.mem_filter.mp hi).1).1
  obtain ⟨i,hi,hd⟩ := origin_maxima hj hl
  obtain ⟨hj',he,_⟩ := origin_hot_row (Nat.zero_lt_of_lt hp.large) hz hb hj
  have hi' := origin_layer_row hz (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  have hv : j∈originRows p i := (origin_rows_iff hi'.1).mpr ⟨hd,fun h=>he (by
    rw [Nat.dvd_div_iff_mul_dvd hj'.2.2]
    exact Nat.dvd_trans ((Nat.dvd_div_iff_mul_dvd hd).mp h) hi'.2.2)⟩
  exact Finset.mem_biUnion.mpr ⟨i,hi,origin_layer_target hz (Finset.mem_filter.mp hj).1 hi' hv hk⟩

end A211384Rounding
#print axioms A211384Rounding.origin_hot_spread
#print axioms A211384Rounding.origin_tip_count
