import A211384Track22FivePick

/-!
# Nine distinct large divisors via their complementary factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A B C D E s : Nat} {l : List Nat}

theorem nodup_center (hy : 0<y) (hl : l.Nodup) (hd : ∀ i∈l, i∣y) :
    (l.map (y/·)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ hl
  intro i j hi hj hne he
  have hh := Nat.mul_div_cancel' (hd i hi)
  have hg := Nat.mul_div_cancel' (hd j hj)
  rw [he] at hh
  exact hne (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left
    (by omega : 0<j*(y/j))) (hh.trans hg.symm))

theorem nodup_five_indices (hf : FiveFactors y p q r s u) :
    [p,q,r,s,u,p*q,p*r,p*s,p*u].Nodup := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf.order
  obtain ⟨hp,hq,hr,hs,hu⟩ := hf.primes
  have hp' := hp.large
  have hi := Nat.mul_lt_mul_of_pos_left h₂ (by omega : 0<p)
  have hj := Nat.mul_lt_mul_of_pos_left h₃ (by omega : 0<p)
  have hk := Nat.mul_lt_mul_of_pos_left h₄ (by omega : 0<p)
  have hh : [p,q,r,s,u] ++ [p*q,p*r,p*s,p*u] = [p,q,r,s,u,p*q,p*r,p*s,p*u] := rfl
  rw [←hh,List.nodup_append]
  refine ⟨by simp;omega,by simp;omega,?_⟩
  intro i hi' j hj' he
  have hl : IsPrime i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi'
    rcases hi' with rfl|rfl|rfl|rfl|rfl <;> assumption
  have hv : ∃ k, 1<k ∧ j=p*k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj'
    rcases hj' with rfl|rfl|rfl|rfl
    · exact ⟨q,by omega,rfl⟩
    · exact ⟨r,by omega,rfl⟩
    · exact ⟨s,by omega,rfl⟩
    exact ⟨u,by omega,rfl⟩
  obtain ⟨k,hk',hx⟩ := hv
  have := (hl.factors p ⟨k,he.trans hx⟩).resolve_left (by omega)
  have hlt := lt_index hk' (by omega : 0<p)
  rw [Nat.mul_comm] at hlt
  omega

theorem nine_distinct (hf : FiveFactors y p q r s u) (hy : 0<y)
    (ha : y=p*A) (hb : y=q*B) (hc : y=r*C) (hd : y=s*D) (he : y=u*E)
    (h₁ : p∣B) (h₂ : p∣C) (h₃ : p∣D) (h₄ : p∣E) :
    (nineList p A B C D E).Nodup := by
  have hm (i j : Nat) (hi : y=i*j) (hj : p∣j) : y=p*i*(j/p) := by
    rw [hi,Nat.mul_comm p i,Nat.mul_assoc,Nat.mul_div_cancel' hj]
  have hs := hm _ _ hb h₁
  have ht := hm _ _ hc h₂
  have hv := hm _ _ hd h₃
  have hw := hm _ _ he h₄
  have h := nodup_center hy (nodup_five_indices hf) (by
    simp only [List.forall_mem_cons]
    exact ⟨⟨_,ha⟩,⟨_,hb⟩,⟨_,hc⟩,⟨_,hd⟩,⟨_,he⟩,⟨_,hs⟩,⟨_,ht⟩,⟨_,hv⟩,⟨_,hw⟩,by simp⟩)
  have hh (i j : Nat) (hi : y=i*j) : y/i=j := by
    have hi' := Nat.pos_of_mul_pos_right (by omega : 0<i*j)
    rw [hi,Nat.mul_div_cancel_left _ hi']
  simp only [List.map_cons,List.map_nil,hh _ _ ha,hh _ _ hb,hh _ _ hc,hh _ _ hd,
    hh _ _ he,hh _ _ hs,hh _ _ ht,hh _ _ hv,hh _ _ hw] at h
  exact h

end A211384Rounding
#print axioms A211384Rounding.nodup_center
#print axioms A211384Rounding.nodup_five_indices
#print axioms A211384Rounding.nine_distinct
