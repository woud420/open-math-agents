import A211384Track22FiniteGreedyOriginRetainSlab

/-!
# Bounding a product ratio on a union from bounds on its members and on their intersections
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {D C : Nat → Nat} {A : Nat → Finset Nat} {l e f : Finset Nat}

def OriginRatio (D C : Nat → Nat) (l : Finset Nat) (b : Nat) :=
  ∏ i∈l,D i ≤ b*∏ i∈l,C i

theorem origin_ratio_union (hd : ∀ i∈l,0<D i) (hc : ∀ i∈l,0<C i)
    (hl : OriginRatio D C l b) (he : OriginRatio D C e c)
    (hf : OriginRatio C D (l ∩ e) k) : OriginRatio D C (l ∪ e) (b*c*k) := by
  have hp := Nat.mul_pos
    (Finset.prod_pos (s:=l∩e) (f:=D) fun _ hi=>hd _ (Finset.mem_inter.mp hi).1)
    (Finset.prod_pos (s:=l∩e) (f:=C) fun _ hi=>hc _ (Finset.mem_inter.mp hi).1)
  have ht := Nat.mul_le_mul (Nat.mul_le_mul hl he) hf
  rw [←Finset.prod_union_inter] at ht
  unfold OriginRatio
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [←Nat.mul_assoc]
  apply le_trans ht
  rw [show b*(∏ i∈l,C i)*(c*(∏ i∈e,C i))=b*c*((∏ i∈l,C i)*(∏ i∈e,C i))
    by ac_rfl,←Finset.prod_union_inter]
  apply le_of_eq
  ring

theorem origin_ratio_many (hd : ∀ i∈l,∀ j∈A i,0<D j) (hc : ∀ i∈l,∀ j∈A i,0<C j)
    (hl : ∀ i∈l,OriginRatio D C (A i) b)
    (he : ∀ i∈l,(A i).card≤s)
    (hf : ∀ i∈l,∀ u∈l, i≠u → ∀ j∈A i,j∈A u → C j≤c*D j) (hc' : 0<c) :
    OriginRatio D C (l.biUnion A) ((b*c^s)^l.card) := by
  induction l using Finset.induction_on with
  | empty => simp [OriginRatio]
  | @insert i l hi ih =>
    have hi' : i∈insert i l := Finset.mem_insert_self ..
    have sub : l⊆insert i l := Finset.subset_insert ..
    have h₁ := ih (fun j hj=>hd j (sub hj)) (fun j hj=>hc j (sub hj))
      (fun j hj=>hl j (sub hj)) (fun j hj=>he j (sub hj))
      (fun j hj u hu=>hf j (sub hj) u (sub hu))
    have h₂ : OriginRatio C D (A i ∩ l.biUnion A) (c^s) := by
      have h₃ : ∀ j∈A i ∩ l.biUnion A,C j≤c*D j := by
        intro j hj
        obtain ⟨hj,hu⟩ := Finset.mem_inter.mp hj
        obtain ⟨u,hu,h⟩ := Finset.mem_biUnion.mp hu
        exact hf i hi' u (sub hu) (by rintro rfl;exact hi hu) _ hj h
      have h₄ := Finset.prod_le_prod' h₃
      rw [Finset.prod_mul_distrib,Finset.prod_const] at h₄
      exact le_trans h₄ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc' (le_trans
        (Finset.card_le_card Finset.inter_subset_left) (he i hi'))))
    rw [Finset.biUnion_insert,Finset.card_insert_of_notMem hi,Nat.pow_succ,
      show (b*c^s)^l.card*(b*c^s)=b*(b*c^s)^l.card*c^s by ac_rfl]
    exact origin_ratio_union (hd _ hi') (hc _ hi') (hl _ hi') h₁ h₂

end A211384Rounding
#print axioms A211384Rounding.origin_ratio_many
