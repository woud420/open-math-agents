import A211384Track22FiniteGreedyOriginWidePrice

/-!
# Charging short deletions to the product of their odd covering indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_wide_pack (h : Prior n) (hd : 1<d)
    (S : Finset Nat) (f g : Nat → Nat)
    (hf : ∀ i∈S,0<f i ∧ ¬2∣f i ∧ g i≤a (f i*d))
    (hb : (∏ i∈S,f i)*d<n) :
    (∏ i∈S,g i)*a d≤a ((∏ i∈S,f i)*d)*a d^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hh := hf i (Finset.mem_insert_self ..)
    have hv := fun j (hj : j∈S)=>hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Nat.mul_assoc] at hb
    have hm : 0<∏ j∈S,f j := Finset.prod_pos fun j hj=>(hv j hj).1
    have hl := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hh.1) hb
    have hc := ih hv hl
    have hp := h.product hh.1 hm hd (.inl hh.2.1) hb
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      Nat.mul_assoc, Nat.mul_assoc (f i)]
    apply le_trans (Nat.mul_le_mul hh.2.2 hc)
    rw [←Nat.mul_assoc,Nat.pow_succ]
    exact le_trans (Nat.mul_le_mul_right _ hp) (le_of_eq (by ac_rfl))

theorem Peak.origin_wide_pack (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (he : z.primeFactors.card=7) (hp : 17≤p) (f : Nat → Nat)
    (hu : ∀ i∈z.primeFactors,0<f i ∧ ¬2∣f i ∧ originShortTerm p z i≤a (f i*(z-1))) :
    p<11*(∏ i∈z.primeFactors,f i) := by
  by_contra! hl
  have h₁ := Nat.mul_le_mul_right (z-1) hl
  rw [Nat.mul_assoc 11] at h₁
  have h₂ := le_trans h₁ (Nat.mul_le_mul_left p (Nat.sub_le _ 1))
  have h₃ : p*z<p*p*z := by
    rw [Nat.mul_assoc]
    exact lt_mul_of_one_lt_left (by positivity) (by omega)
  have hv := h.before.origin_wide_pack (by omega : 1<z-1) z.primeFactors f
    (originShortTerm p z) hu (by omega)
  rw [he,show 7=6+1 by decide,Nat.pow_succ,←Nat.mul_assoc] at hv
  have h₄ := Nat.le_of_mul_le_mul_right hv (positive (by omega))
  exact Nat.not_lt_of_ge h₂ (h.origin_wide_price hz hs hf hh he hp h₄)

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_wide_pack
#print axioms A211384Rounding.Peak.origin_wide_pack
