import A211384Track22FiniteCofaceTailChoose

/-!
# Deleting rows from both sides at once counts each lost prime only once
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e L E : Finset Nat} {D C W V : Nat → Nat}

def cutLost (x : Nat) (D C : Nat → Nat) (l e L E : Finset Nat) :=
  cutSet x D C l e \ cutSet x D C L E

theorem cut_set_mono (hl : L⊆l) (he : E⊆e) :
    cutSet x D C L E⊆cutSet x D C l e := by
  intro t ht
  obtain ⟨ht,h₁,h₂⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨ht,Nat.dvd_trans h₁ (Finset.lcm_dvd fun _ hi=>
    Finset.dvd_lcm (hl hi)),Nat.dvd_trans h₂ (Finset.lcm_dvd fun _ hi=>Finset.dvd_lcm (he hi))⟩

theorem CutMin.lost (h : CutMin x b D C W V l e) (hl : L⊆l) (he : E⊆e)
    (hn : L.card+E.card<l.card+e.card) :
    (∏ i∈l \ L,W i)*(∏ j∈e \ E,V j)<∏ t∈cutLost x D C l e L E,fullPart x t := by
  have hu := h.1
  have hv := h.2 L hl E he hn
  have hw : cutCost b W V l e=((∏ i∈l \ L,W i)*(∏ j∈e \ E,V j))*cutCost b W V L E := by
    unfold cutCost
    rw [←Finset.prod_sdiff (f:=W) hl,←Finset.prod_sdiff (f:=V) he]
    ac_rfl
  rw [hw,cutValue,←Finset.prod_sdiff (cut_set_mono hl he)] at hu
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hu (Nat.mul_le_mul_left _ hv))

theorem CutMin.swap (h : CutMin x b D C W V l e) : CutMin x b C D V W e l := by
  have he (u v : Finset Nat) : cutValue x C D v u=cutValue x D C u v := by
    simp only [cutValue,cutSet,and_comm]
  unfold CutMin
  rw [he,cutCost,Nat.mul_comm (∏ i∈e,V i)]
  refine ⟨h.1,?_⟩
  intro v hv u hu hm
  rw [he,cutCost,Nat.mul_comm (∏ i∈v,V i)]
  exact h.2 _ hu _ hv (by omega)

end A211384Rounding
#print axioms A211384Rounding.cut_set_mono
#print axioms A211384Rounding.CutMin.lost
#print axioms A211384Rounding.CutMin.swap
