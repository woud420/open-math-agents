import A211384Track22FiniteReturnCommonSide

/-!
# Two paired contributions covering every large divisor with at most two prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnCommon (p q z b r s u v : Nat) :=
  r∈z.primeFactors ∧ s∈z.primeFactors ∧ u∈z.primeFactors ∧ v∈z.primeFactors ∧
    p<r ∧ p<s ∧ q<u ∧ q<v ∧
    1<jointCell p q z r u ∧ 1<jointCell p q z s v ∧
    b∣Nat.lcm (jointCell p q z r u) (jointCell p q z s v)

theorem Peak.return_common_pair (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hp : ReturnRough p z 1) (hq : ReturnRough q z 1)
    (hd : b∣requirement p q z) (ht : b.primeFactors.card≤2)
    (hy : a (z-1)<6*b) : ∃ r s u v,ReturnCommon p q z b r s u v := by
  obtain ⟨_,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨e,he,hl,hg,hu⟩ := return_common h.pair.left h.pair.right (by omega) ha hb hd
  have hi := h.pair.left.large
  have hj := h.pair.right.large
  have hv (r u : Nat) (hm : (r,u)∈e) :
      r∈z.primeFactors ∧ u∈z.primeFactors ∧ p<r ∧ q<u ∧ 1<jointCell p q z r u := by
    obtain ⟨hr,ht⟩ := Finset.mem_product.mp (he hm)
    have he : 1<jointCell p q z r u := hu _ hm
    exact ⟨hr,ht,(return_common_side hi hj hr ht he hp).1,
      (return_common_side hj hi ht hr (by rw [joint_cell_swap];exact he) hq).1,he⟩
  have h₁ : e.card=2 := by
    by_contra h₁
    by_cases h₀ : e.card=0
    · rw [Finset.card_eq_zero.mp h₀,Finset.lcm_empty] at hg
      have := Nat.le_of_dvd (by decide : 0<1) hg
      have := step_base_size (by omega : 26≤z)
      omega
    obtain ⟨⟨r,u⟩,heq⟩ := Finset.card_eq_one.mp (by omega : e.card=1)
    rw [heq,Finset.lcm_singleton,normalize_eq] at hg
    obtain ⟨hr,ht,h₀,_,hh⟩ := hv r u (by rw [heq];simp)
    exact Nat.not_lt_of_ge (return_cut_bill hr h₀ (h.return_six_cut hz hc hs hf hr)
      (by omega) (Nat.dvd_trans hg (return_common_side hi hj hr ht hh hp).2)) hy
  obtain ⟨⟨r,u⟩,⟨s,v⟩,_,heq⟩ := Finset.card_eq_two.mp h₁
  obtain ⟨hr,hu,hr',hu',h₁⟩ := hv r u (by rw [heq];simp)
  obtain ⟨hs,hv,hs',hv',h₂⟩ := hv s v (by rw [heq];simp)
  rw [heq,Finset.lcm_insert,Finset.lcm_singleton,normalize_eq] at hg
  exact ⟨r,s,u,v,hr,hs,hu,hv,hr',hs',hu',hv',h₁,h₂,hg⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.return_common_pair
