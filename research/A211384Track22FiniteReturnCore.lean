import A211384Track22FiniteReturnResidual

/-!
# Expressing a large part of the base using a minimal set of prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_lcm_support {l : Finset Nat} {f : Nat → Nat}
    (hs : 0<s) (hl : ∀ i∈l,0<f i) (hd : s∣l.lcm f) :
    ∃ e⊆l,e.card≤s.primeFactors.card ∧ s∣e.lcm f := by
  let P := fun n=>∃ e : Finset Nat,e⊆l ∧ e.card=n ∧ s∣e.lcm f
  obtain ⟨_,⟨e,he,rfl,hg⟩,ht⟩ := least_of_exists (P:=P) ⟨_,l,Finset.Subset.refl _,rfl,hd⟩
  refine ⟨e,he,?_,hg⟩
  have hu (i : Nat) (hi : i∈e) :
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

theorem return_base_lcm (hz : 0<z) (he : a z=modulus z) (hd : s∣a z) :
    ∃ e⊆z.primeFactors,e.card≤s.primeFactors.card ∧ s∣e.lcm (fun r=>a (z/r)) := by
  apply return_lcm_support (Nat.pos_of_dvd_of_pos hd (positive hz))
    (fun r hr=>positive (tie_mass_div hr).1)
  apply Nat.dvd_trans hd
  rw [he]
  apply (part_spec ..).mpr
  intro d _ hl hj
  obtain ⟨r,x,hr,hu,hv⟩ := prime_deletion hl hj
  have hi : r∈z.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,⟨x,hu⟩,hz.ne'⟩
  apply Nat.dvd_trans _ (Finset.dvd_lcm hi)
  rw [hu,Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hr.large)]
  exact divides hv

theorem return_base_partition {e : Finset Nat} (hz : 0<z) (he : e⊆z.primeFactors)
    (hl : s∣e.lcm (fun r=>a (z/r))) (hs : 1<s) :
    ∃ p x, ∃ l : List Nat, z=p*x ∧ IsPrime p ∧ 0<x ∧ l.Pairwise (· > ·) ∧
      (∀ i∈l,∃ r,IsPrime r ∧ p<r ∧ x=r*i) ∧ l.length+1=e.card ∧ s∣fee p l*a x := by
  have hh : e.Nonempty := by
    by_contra! hh
    rw [hh,Finset.lcm_empty] at hl
    exact Nat.ne_of_gt hs (Nat.eq_one_of_dvd_one hl)
  let p := e.min' hh
  have hp : p∈e := Finset.min'_mem e hh
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp (he hp)
  let x := z/p
  have hn := hp'.one_lt
  have hx : 0<x := (tie_mass_div (he hp)).1
  have hu : z=p*x := (Nat.mul_div_cancel' hd).symm
  let f := fun r=>x/r
  have h₁ : ∀ r∈e.erase p,IsPrime r ∧ p<r ∧ x=r*f r ∧ z/r=p*f r := by
    intro r hr
    obtain ⟨hi,hm⟩ := Finset.mem_erase.mp hr
    obtain ⟨ht,hv,_⟩ := Nat.mem_primeFactors.mp (he hm)
    have hh' : p≤r := Finset.min'_le _ _ hm
    rw [hu] at hv
    have hf : r∣x := (ht.dvd_mul.mp hv).resolve_left
      (fun hd=>hi (((prime_iff.mpr hp').factors _ hd).resolve_left (by have := ht.one_lt;omega)))
    have hg : x=r*f r := (Nat.mul_div_cancel' hf).symm
    refine ⟨prime_iff.mpr ht,by omega,hg,?_⟩
    have h₀ : z=r*(p*f r) := by rw [hu,hg,Nat.mul_left_comm]
    exact (congrArg (· /r) h₀).trans (Nat.mul_div_cancel_left _ ht.pos)
  let w := ((e.erase p).image f).sort (· ≥ ·)
  have ho : w.Pairwise (· > ·) := (Finset.sortedGT_sort _).pairwise
  have hi : Set.InjOn f (e.erase p) := by
    intro r hr t ht heq
    have hv := (h₁ r hr).2.2.1
    have hw := (h₁ t ht).2.2.1
    exact Nat.mul_right_cancel (Nat.pos_of_mul_pos_left
      (by rw [←hw];exact hx : 0<t*f t)) (by rw [hw,heq] at hv;exact hv.symm)
  refine ⟨p,x,w,hu,prime_iff.mpr hp',hx,ho,?_,?_,?_⟩
  · intro i hw
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (Finset.mem_sort (α:=Nat) (r:=(· ≥ ·)) |>.mp hw)
    exact ⟨r,(h₁ _ hr).1,(h₁ _ hr).2.1,(h₁ _ hr).2.2.1⟩
  · have := Finset.card_pos.mpr hh
    simp only [w,Finset.length_sort,Finset.card_image_of_injOn hi,Finset.card_erase_of_mem hp]
    omega
  apply Nat.dvd_trans hl
  apply Finset.lcm_dvd
  intro r hr
  by_cases hn : r=p
  · subst r
    exact Nat.dvd_mul_left ..
  have ht := Finset.mem_erase.mpr ⟨hn,hr⟩
  obtain ⟨_,_,h₂,h₃⟩ := h₁ r ht
  have hm : f r∈w := Finset.mem_sort (α:=Nat) (r:=(· ≥ ·)) |>.mpr (Finset.mem_image_of_mem _ ht)
  rw [h₃,←quot p (f r)]
  exact Nat.mul_dvd_mul (fee_dvd hm) (divides ⟨r,by rw [h₂,Nat.mul_comm]⟩)

end A211384Rounding
#print axioms A211384Rounding.return_lcm_support
#print axioms A211384Rounding.return_base_lcm
#print axioms A211384Rounding.return_base_partition
