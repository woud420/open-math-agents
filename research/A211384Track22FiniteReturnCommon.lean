import A211384Track22FiniteReturnPairDescent
import A211384Track22FiniteJointLossCells

/-!
# A minimal two-sided family of prime deletions with no unused entries
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_lcm_used {l : Finset (Nat × Nat)} {f : Nat × Nat → Nat}
    (hs : 0<s) (hl : ∀ i∈l,0<f i) (hd : s∣l.lcm f) :
    ∃ e⊆l,e.card≤s.primeFactors.card ∧ s∣e.lcm f ∧ ∀ i∈e,1<f i := by
  let P := fun n=>∃ e : Finset (Nat × Nat),e⊆l ∧ e.card=n ∧ s∣e.lcm f
  obtain ⟨_,⟨e,he,rfl,hg⟩,ht⟩ := least_of_exists (P:=P) ⟨_,l,Finset.Subset.refl _,rfl,hd⟩
  have hu (i : Nat × Nat) (hi : i∈e) :
      ∃ t∈s.primeFactors,∃ k,t^k∣f i ∧ ¬t^k∣(e.erase i).lcm f := by
    have hh : ¬s∣(e.erase i).lcm f := fun h=>ht _ (Finset.card_lt_card (Finset.erase_ssubset hi))
      ⟨e.erase i,Finset.Subset.trans (Finset.erase_subset _ _) he,rfl,h⟩
    have hv : 0<(e.erase i).lcm f :=
      Nat.pos_of_dvd_of_pos (Finset.lcm_dvd fun _ hj=>Finset.dvd_prod_of_mem f hj)
        (Finset.prod_pos fun j hj=>hl j (he (Finset.mem_erase.mp hj).2))
    obtain ⟨t,k,hr,hk,h₁,h₂⟩ := corner_factor hs hv hh
    have h₃ := Nat.dvd_trans (dvd_pow_self t hk.ne') h₁
    refine ⟨t,Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,h₃,hs.ne'⟩,k,?_,h₂⟩
    have h₄ := Nat.dvd_trans h₁ hg
    have h₅ := show (insert i (e.erase i)).lcm f=Nat.lcm (f i) ((e.erase i).lcm f) by rw [Finset.lcm_insert];rfl
    rw [Finset.insert_erase hi] at h₅
    rw [h₅] at h₄
    exact (rise_two_powers (hl i (he hi)) hv hr h₄).resolve_right h₂
  refine ⟨e,he,?_,hg,?_⟩
  case refine_2 =>
    intro i hi
    obtain ⟨t,ht,k,h₁,h₂⟩ := hu i hi
    by_contra! hh
    have hv := hl i (he hi)
    apply h₂
    rw [show f i=1 by omega] at h₁
    exact Nat.dvd_trans h₁ (one_dvd _)
  choose! g hg using hu
  apply Finset.card_le_card_of_injOn g
  · exact fun _ hi=>(hg _ hi).1
  intro i hi j hj heq
  obtain ⟨k,h₁,h₂⟩ := (hg i hi).2
  obtain ⟨d,h₃,h₄⟩ := (hg j hj).2
  rw [heq] at h₁ h₂
  by_contra hn
  rcases le_total k d with hh|hh
  · exact h₂ (Nat.dvd_trans (Nat.pow_dvd_pow _ hh)
      (Nat.dvd_trans h₃ (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨Ne.symm hn,hj⟩))))
  exact h₄ (Nat.dvd_trans (Nat.pow_dvd_pow _ hh)
    (Nat.dvd_trans h₁ (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hn,hi⟩))))

def returnCells (z : Nat) := z.primeFactors ×ˢ z.primeFactors

def returnDue (p q z : Nat) (v : Nat × Nat) := jointCell p q z v.1 v.2

theorem return_common (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hd : s∣requirement p q z) :
    ∃ e⊆returnCells z, e.card≤s.primeFactors.card ∧
      s∣e.lcm (returnDue p q z) ∧ ∀ i∈e,1<returnDue p q z i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  apply return_lcm_used (Nat.pos_of_dvd_of_pos hd (requirement_pos hp' hq' hz))
  · rintro ⟨r,t⟩ hr
    obtain ⟨hr,ht⟩ := Finset.mem_product.mp hr
    exact joint_cell_pos hp' hq' hr ht
  apply Nat.dvd_trans hd
  rw [corner_exact hp hq hz ha hb]
  apply Finset.lcm_dvd
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hij
  obtain ⟨u,v,hu,hv,hd'⟩ := prime_cut_raw hp' hq' hi hj
  apply Nat.dvd_trans hd'
  have ht := Finset.dvd_lcm (f:=returnDue p q z)
    (show (z/u,z/v)∈returnCells z from Finset.mem_product.mpr ⟨hu.joint.1,hv.joint.1⟩)
  simpa only [returnDue,jointCell,hu.joint.2,hv.joint.2] using ht

end A211384Rounding
#print axioms A211384Rounding.return_lcm_used
#print axioms A211384Rounding.return_common
