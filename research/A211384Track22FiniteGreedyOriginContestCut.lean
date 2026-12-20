import A211384Track22FiniteGreedyOriginContest

/-!
# Each chosen deletion must lose on its private factors and gain on the shared factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D C W : Nat → Nat} {A : Nat → Finset Nat}

def originPrivate (A : Nat → Finset Nat) (l : Finset Nat) (i : Nat) :=
  A i \ (l.erase i).biUnion A
def originOverlap (A : Nat → Finset Nat) (l : Finset Nat) (i : Nat) :=
  A i ∩ (l.erase i).biUnion A

theorem origin_cut_product (A : Nat → Finset Nat) (l : Finset Nat) (i : Nat) (D : Nat → Nat) :
    (∏ j∈originPrivate A l i,D j)*(∏ j∈originOverlap A l i,D j) = ∏ j∈A i,D j := by
  have hu := Finset.prod_sdiff (f:=D)
    (show originOverlap A l i⊆A i from Finset.inter_subset_left)
  rw [originOverlap,Finset.sdiff_inter_self_left] at hu
  exact hu

theorem OriginContest.both (h : OriginContest A D C W l)
    (hi : i∈l) (hn : ¬OriginContest A D C W (l.erase i)) (ht : W i=b*d)
    (he : OriginRatio D C (A i) b) (hd : ∀ j∈A i,0<D j) :
    (b*d)*(∏ j∈originPrivate A l i,C j)< ∏ j∈originPrivate A l i,D j ∧
    d*(∏ j∈originOverlap A l i,D j)< ∏ j∈originOverlap A l i,C j := by
  have hv := h.private_part hi hn
  rw [ht] at hv
  refine ⟨hv,?_⟩
  have h₁ : 0<∏ j∈originOverlap A l i,D j :=
    Finset.prod_pos fun _ hj=>hd _ (Finset.mem_inter.mp hj).1
  have h₂ := Nat.mul_lt_mul_of_pos_right hv h₁
  unfold OriginRatio at he
  rw [←origin_cut_product A l i D,←origin_cut_product A l i C] at he
  unfold originPrivate at he
  have h₃ := lt_of_lt_of_le h₂ he
  apply Nat.lt_of_mul_lt_mul_left (a:=b*∏ j∈originPrivate A l i,C j)
  unfold originPrivate
  convert h₃ using 1 <;> ac_rfl

theorem origin_cap_weight (hz : 0<z) (p z₀ : Nat) (h₁ : l⊆originCaps p z) :
    (∏ i∈l,(z/i)^z₀) ≤ z^z₀ := by
  have hv : Set.InjOn (fun i=>z/i) ↑l := by
    intro i hi j hj he
    have ha := ((origin_caps_iff hz).mp (h₁ hi)).1.1.complement
    have hb := ((origin_caps_iff hz).mp (h₁ hj)).1.1.complement
    apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt ha.1)
    exact ha.2.2.trans (by rw [show z/i=z/j from he];exact hb.2.2.symm)
  have hu : l.image (fun i=>z/i)⊆z.primeFactors := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨⟨h₁,h₂⟩,_⟩ := (origin_caps_iff hz).mp (h₁ hi)
    exact Nat.mem_primeFactors.mpr ⟨prime_iff.mp h₂,h₁.complement.2.1,hz.ne'⟩
  rw [Finset.prod_pow]
  apply Nat.pow_le_pow_left
  apply Nat.le_of_dvd hz
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun r=>r) hu
  rw [Finset.prod_image hv] at h
  exact Nat.dvd_trans h (Nat.prod_primeFactors_dvd _)

end A211384Rounding
#print axioms A211384Rounding.OriginContest.both
#print axioms A211384Rounding.origin_cap_weight
