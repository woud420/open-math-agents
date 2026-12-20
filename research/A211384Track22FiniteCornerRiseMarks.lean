import A211384Track22FiniteCornerRiseSplit

/-!
# Distinct private primes in the earlier denominators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def RiseMark (p q : Nat) (l : Finset Nat) (i t : Nat) :=
  IsPrime t ∧ ∃ k, 0<k ∧ t^k∣lossDiv p q i ∧
    ∀ j∈l, j≠i → ¬t^k∣lossDiv p q j

theorem RiseMinimal.mark (h : RiseMinimal p q z m l) (hp : Peak p q z)
    (hi : i∈l) : ∃ t, RiseMark p q l i t := by
  have hv := Nat.zero_lt_of_lt hp.pair.left.large
  have hu := Nat.zero_lt_of_lt hp.pair.right.large
  obtain ⟨hi',ht⟩ := h.rows _ hi
  have hh := (hp.rise_collision hi' ht (h.each hv hu hi)).2
  have hd : 0<debtLCM p q (l.erase i) := by
    have hc : 0<∏ j∈l.erase i, lossDiv p q j :=
      Finset.prod_pos fun j hj=>loss_pos hv (h.rows j (Finset.mem_erase.mp hj).2).1.1
    exact Nat.pos_of_dvd_of_pos (Finset.lcm_dvd fun j hj=>Finset.dvd_prod_of_mem _ hj) hc
  obtain ⟨t,k,h₁,h₂,h₃,h₄⟩ := corner_factor (loss_pos hv hi'.1) hd hh
  exact ⟨t,h₁,k,h₂,h₃,fun j hj hn hdiv=>h₄
    (Nat.dvd_trans hdiv (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hn,hj⟩)))⟩

theorem RiseMark.separate (h : RiseMark p q l i t) (h' : RiseMark p q l j t)
    (hi : i∈l) (hj : j∈l) : i=j := by
  obtain ⟨_,k,_,hd,he⟩ := h
  obtain ⟨_,s,_,hs,ht⟩ := h'
  by_contra hn
  rcases le_total k s with hh|hh
  · exact he _ hj (Ne.symm hn) (Nat.dvd_trans (Nat.pow_dvd_pow t hh) hs)
  exact ht _ hi hn (Nat.dvd_trans (Nat.pow_dvd_pow t hh) hd)

theorem RiseMinimal.distinct (h : RiseMinimal p q z m l) (hp : Peak p q z) :
    l.card≤(debtLCM p q l).primeFactors.card := by
  have hv := Nat.zero_lt_of_lt hp.pair.left.large
  have hd : 0<debtLCM p q l := by
    have hc : 0<∏ j∈l, lossDiv p q j := Finset.prod_pos fun j hj=>loss_pos hv (h.rows j hj).1.1
    exact Nat.pos_of_dvd_of_pos (Finset.lcm_dvd fun j hj=>Finset.dvd_prod_of_mem _ hj) hc
  choose! f hf using fun i hi=>h.mark hp (i:=i) hi
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    obtain ⟨ht,k,hk,h₁,_⟩ := hf i hi
    exact Nat.mem_primeFactors.mpr ⟨prime_iff.mp ht,Nat.dvd_trans (dvd_pow_self _ (by omega : k≠0))
      (Nat.dvd_trans h₁ (Finset.dvd_lcm hi)),by omega⟩
  intro i hi j hj he
  exact (hf i hi).separate (by rw [he];exact hf j hj) hi hj

end A211384Rounding
#print axioms A211384Rounding.RiseMinimal.mark
#print axioms A211384Rounding.RiseMark.separate
#print axioms A211384Rounding.RiseMinimal.distinct
