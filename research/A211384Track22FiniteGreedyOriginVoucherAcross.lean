import A211384Track22FiniteGreedyOriginVoucherRoute

/-!
# Distinct suppliers of the intersection are incomparable across the selected cut
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originAcross (p : Nat) (l : Finset Nat) (i : Nat) :=
  (l.erase i).biUnion (fun j=> (p*p*j).divisors \ (p*j).divisors)

theorem origin_across_iff (hp : IsPrime p) (hz : 0<z) (hl : l⊆originCaps p z) :
    v∈originAcross p l i ↔ (∃ j∈l,j≠i ∧ v∣p*p*j) ∧ ¬v∣p*z := by
  have hp' := Nat.zero_lt_of_lt hp.large
  constructor
  · intro hv
    obtain ⟨j,hj,hh⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨he,hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨hd,hm⟩ := Finset.mem_sdiff.mp hh
    have hd' := (Nat.mem_divisors.mp hd).1
    refine ⟨⟨j,hj,he,hd'⟩,?_⟩
    exact fun h=>hm (Nat.mem_divisors.mpr ⟨origin_edge_old hp hz (hl hj) hd' h,
      (Nat.mul_pos hp' ((origin_caps_iff hz).mp (hl hj)).1.1.1).ne'⟩)
  rintro ⟨⟨j,hj,he,hd⟩,hm⟩
  have hv := ((origin_caps_iff hz).mp (hl hj)).1.1
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨he,hj⟩,
    Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨hd,(Nat.mul_pos (Nat.mul_pos hp' hp') hv.1).ne'⟩,
      fun h=>hm (Nat.dvd_trans (Nat.mem_divisors.mp h).1 (Nat.mul_dvd_mul_left p hv.2.2))⟩⟩

theorem origin_across_pair (hp : IsPrime p) (hz : 0<z) (hl : l⊆originCaps p z)
    (hi : i∈l) (hu : u∈originTill p l i) (hv : v∈originAcross p l i) :
    u∈(p*z).properDivisors ∧ v∈(p*p*z).properDivisors ∧ ¬v∣p*z ∧ ¬u∣v ∧ ¬v∣u := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have h₁ : ∀ j∈l,CornerIndex z j := fun _ hj=>((origin_caps_iff hz).mp (hl hj)).1.1
  have h₂ : ∀ j∈l,0<j := fun _ hj=>(h₁ _ hj).1
  obtain ⟨hd,he⟩ := (origin_till_iff hp' h₂ hi).mp hu
  obtain ⟨⟨j,hj,hn,hh⟩,hm⟩ := (origin_across_iff hp hz hl).mp hv
  have hu' := Nat.dvd_trans hd (Nat.mul_dvd_mul_left p (h₁ i hi).2.2)
  refine ⟨Nat.mem_properDivisors.mpr ⟨hu',lt_of_le_of_lt
    (Nat.le_of_dvd (Nat.mul_pos hp' (h₂ i hi)) hd) (Nat.mul_lt_mul_of_pos_left (h₁ i hi).2.1 hp')⟩,
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_trans hh (Nat.mul_dvd_mul_left _ (h₁ j hj).2.2),lt_of_le_of_lt
    (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hp' hp') (h₂ j hj)) hh)
      (Nat.mul_lt_mul_of_pos_left (h₁ j hj).2.1 (Nat.mul_pos hp' hp'))⟩,hm,?_,
    fun h=>hm (Nat.dvd_trans h hu')⟩
  exact fun h=>he j hj hn (origin_edge_old hp hz (hl hj) (Nat.dvd_trans h hh) hu')

end A211384Rounding
#print axioms A211384Rounding.origin_across_pair
#print axioms A211384Rounding.origin_across_iff
