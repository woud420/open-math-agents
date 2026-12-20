import A211384Track22FiniteJointLossStripDebit

/-!
# Irredundant covers distinguish the contributing prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_uniq_cover {l : Finset Nat} {f : Nat → Nat}
  (hs : 0<s) (hl : ∀ i∈l,0<f i) (hd : s∣l.lcm f) :
  ∃ e⊆l,s∣e.lcm f ∧ ∀ i∈e,∃ t k,IsPrime t ∧ 0<k ∧ t^k∣s ∧ t^k∣f i ∧ ¬t^k∣(e.erase i).lcm f := by
  let P := fun n=>∃ e : Finset Nat,e⊆l ∧ e.card=n ∧ s∣e.lcm f
  obtain ⟨_,⟨e,he,rfl,hg⟩,ht⟩ := least_of_exists (P:=P) ⟨_,l,Finset.Subset.refl _,rfl,hd⟩
  refine ⟨e,he,hg,?_⟩
  intro i hi
  have hh : ¬s∣(e.erase i).lcm f := fun h=>ht _ (Finset.card_lt_card (Finset.erase_ssubset hi))
    ⟨e.erase i,Finset.Subset.trans (Finset.erase_subset _ _) he,rfl,h⟩
  have hv : 0<(e.erase i).lcm f :=
    Nat.pos_of_dvd_of_pos (Finset.lcm_dvd fun _ hj=>Finset.dvd_prod_of_mem f hj)
      (Finset.prod_pos fun j hj=>hl j (he (Finset.mem_erase.mp hj).2))
  obtain ⟨t,k,hr,hk,h₁,h₂⟩ := corner_factor hs hv hh
  refine ⟨t,k,hr,hk,h₁,?_,h₂⟩
  have h₄ := Nat.dvd_trans h₁ hg
  have h₅ := show (insert i (e.erase i)).lcm f=Nat.lcm (f i) ((e.erase i).lcm f) by rw [Finset.lcm_insert];rfl
  rw [Finset.insert_erase hi] at h₅
  rw [h₅] at h₄
  exact (rise_two_powers (hl i (he hi)) hv hr h₄).resolve_right h₂

def jointNetDebit (x d r : Nat) := residual (jointDebit x r) d

theorem joint_net_debit_cover (hx : 0<x) (ho : ¬2∣15*x) (d : Nat) :
    residual (C 3 5 x) d∣(rungBand (5*x) 5).lcm (jointNetDebit x d) := by
  have hc : 0<C 3 5 x := Nat.pos_of_mul_pos_right (show
      0<C 3 5 x*L 3 5 x by rw [face_pair_mul (by decide) (by decide) hx];exact modulus_pos _)
  apply (residual_spec hc).mpr
  apply Nat.dvd_trans (joint_debit_cover hx ho)
  apply Finset.lcm_dvd
  intro r hr
  exact (residual_spec (joint_debit_pos hr)).mp (Finset.dvd_lcm (f:=jointNetDebit x d) hr)

end A211384Rounding
#print axioms A211384Rounding.joint_uniq_cover
#print axioms A211384Rounding.joint_net_debit_cover
