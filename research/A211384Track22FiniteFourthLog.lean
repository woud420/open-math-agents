import A211384Track22FiniteFourthEffective
import A211384Track22OriginFourthPower

/-!
# An elementary uniform estimate for the number of distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem fourth_small_count (hj : 12≤j) : j*2^(j/2)≤2^(j-1) := by
  have hu : ∀ t : Nat, 6≤t → 2*t+1≤2^(t-1) := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [show t+1-1=t-1+1 by omega,Nat.pow_succ]
      omega
  have hv := hu (j/2) (by omega)
  apply le_trans (Nat.mul_le_mul_right _ (show j≤2^(j/2-1) by omega))
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fourth_count (hz : 0<z) (hu : z<2^(3*i)) (hj : 12≤j)
    (hi : 2^(j-1)≤ i) : j*z.primeFactors.card≤12*i := by
  let e := z.primeFactors.filter (fun r=>2^(j/2)≤r)
  have hl : z.primeFactors ⊆ Finset.range (2^(j/2)) ∪ e := by
    intro r hr
    by_cases he : 2^(j/2)≤r
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,he⟩)
    exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  have hd := le_trans (Finset.card_le_card hl) (Finset.card_union_le _ _)
  rw [Finset.card_range] at hd
  have hk : (2^(j/2))^e.card≤z := by
    rw [←Finset.prod_const]
    apply le_trans (Finset.prod_le_prod' (s:=e) (g:=fun r=>r)
      (fun r hr=>(Finset.mem_filter.mp hr).2))
    exact Nat.le_of_dvd hz (Nat.dvd_trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
      (Nat.prod_primeFactors_dvd z))
  rw [←Nat.pow_mul] at hk
  have hm := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lt_of_le_of_lt hk hu)
  have ha := Nat.mul_le_mul_right e.card (show j≤3*(j/2) by omega)
  rw [Nat.mul_assoc] at ha
  have hb := Nat.mul_le_mul_left j hd
  rw [Nat.mul_add] at hb
  have := fourth_small_count hj
  omega

end A211384Rounding
#print axioms A211384Rounding.fourth_small_count
#print axioms A211384Rounding.fourth_count
