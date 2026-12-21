import A211384Track22FiniteGreedyOriginWidePacketGap

/-!
# Inductively selecting disjoint products of small divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {S K : Finset Nat}

structure OriginPackets (p z k : Nat) (K : Finset Nat) : Prop where
  size : K.card=k
  coprime : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s
  admissible : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p*p<r^3

theorem origin_packet_induction (hp : 0<p) (hb : p*p<(p/3)^3)
    (he : ∀ r∈S,∀ s∈S,r≠s → Nat.Coprime r s) (hs : ∀ r∈S,OriginPacketSize p r)
    (hh : (p/3)^k≤∏ r∈S,r) : ∃ K,OriginPackets p (∏ r∈S,r) k K := by
  induction k generalizing S with
  | zero => exact ⟨∅,by constructor <;> simp⟩
  | succ k ih =>
    rw [Nat.pow_succ] at hh
    have hb' := Nat.mul_pos hp hp
    have hv : 0<p/3 := by
      by_contra! h
      rw [show p/3=0 by omega] at hb
      omega
    have hS := le_trans (Nat.le_mul_of_pos_left (p/3) (Nat.pow_pos (n:=k) hv)) hh
    obtain ⟨T,ht,hbig,hsmall⟩ := origin_packet_gap hp hs
      (lt_of_lt_of_le hb (Nat.pow_le_pow_left hS 3))
    have hc := origin_packet_coprime he ht
    have hd := Finset.prod_sdiff (f:=fun r=>r) ht
    let x := ∏ r∈T,r
    have hx : 1<x := origin_packet_one hp hbig
    have hl : x≤p/3 := (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
      (by rw [Nat.mul_comm];exact hsmall)
    have hr : (p/3)^k≤∏ r∈S \ T,r := by
      apply Nat.le_of_mul_le_mul_right _ (show 0<x by omega)
      rw [show x=_ from rfl,hd]
      exact le_trans (Nat.mul_le_mul_left _ hl) hh
    have hf : S \ T⊆S := Finset.sdiff_subset
    obtain ⟨K,o⟩ := ih (fun _ h₁ _ h₂=>he _ (hf h₁) _ (hf h₂)) (fun _ h=>hs _ (hf h)) hr
    have hK : ∀ r∈K,Nat.Coprime x r :=
      fun _ h=>Nat.Coprime.of_dvd_right (o.admissible _ h).2.2.1 hc
    have h₁ : x∉K := fun h=>hx.ne' ((Nat.coprime_self _).mp (hK _ h))
    refine ⟨insert x K,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem h₁,o.size]
    · intro r hr s hs hne
      rcases Finset.mem_insert.mp hr with rfl|hr <;>
        rcases Finset.mem_insert.mp hs with rfl|hs
      · exact False.elim (hne rfl)
      · exact hK _ hs
      · exact (hK _ hr).symm
      exact o.coprime _ hr _ hs hne
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact ⟨hx,hsmall,Finset.prod_dvd_prod_of_subset _ _ _ ht,hbig⟩
    obtain ⟨hr,ha,hu,hb⟩ := o.admissible _ hr
    exact ⟨hr,ha,Nat.dvd_trans hu (Finset.prod_dvd_prod_of_subset _ _ _ hf),hb⟩

end A211384Rounding
#print axioms A211384Rounding.origin_packet_induction
