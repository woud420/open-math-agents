import A211384Track22FiniteGreedyOriginWidePayCubeCost

/-!
# A chain of earlier multipliers misses exponentially many sites
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K L : Finset Nat} {f : Finset Nat→Nat}

theorem OriginCubeMap.cut (o : OriginCubeMap K n z x u f) (hL : OriginLine L) :
    2^K.card-2-(K.card-1)≤((originPayCube K).image f \ L).card := by
  let V := (originPayCube K).filter fun S=>f S∈L
  have h₁ : V.card≤K.card-1 := by
    rw [←Finset.card_range (K.card-1)]
    apply Finset.card_le_card_of_injOn (fun S=>S.card-1)
    · intro S hs
      obtain ⟨h,h₁⟩ := origin_pay_cube_iff.mp (Finset.mem_filter.mp hs).1
      have h₂ := Finset.card_lt_card h
      exact Finset.mem_range.mpr (show S.card-1<K.card-1 by omega)
    intro S hs T ht he
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hs
    obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp ht
    have h₅ := (origin_pay_cube_iff.mp h₁).2
    have h₆ := (origin_pay_cube_iff.mp h₃).2
    change S.card-1=T.card-1 at he
    rcases hL _ h₂ _ h₄ with h|h
    · exact Finset.eq_of_subset_of_card_le (o.order h₁ h₃ h) (by omega)
    exact (Finset.eq_of_subset_of_card_le (o.order h₃ h₁ h) (by omega)).symm
  have h₂ : L∩(originPayCube K).image f⊆V.image f := by
    intro d hd
    obtain ⟨hd,h⟩ := Finset.mem_inter.mp hd
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨S,Finset.mem_filter.mpr ⟨hs,hd⟩,rfl⟩
  have h₃ := le_trans (Finset.card_le_card h₂) (le_trans Finset.card_image_le h₁)
  rw [Finset.card_sdiff,Finset.card_image_of_injOn o.inj,origin_pay_cube_card]
  omega

theorem OriginCubeMap.debt (o : OriginCubeMap K n z x u f) (hn : 0<n)
    (hx : x∣n) (hu : 0<u) :
    u^(2^K.card-2-(K.card-1))∣originDebt n/originDebt x := by
  have h₀ := Nat.div_pos (Nat.le_of_dvd (origin_debt_pos hn) (origin_debt_mono hn hx))
    (origin_debt_pos (Nat.pos_of_dvd_of_pos hx hn))
  apply (Nat.factorization_prime_le_iff_dvd (Nat.pow_pos hu).ne' h₀.ne').mp
  intro t _
  obtain ⟨L,_,hL,h₁⟩ := origin_line_outside hn hx t
  let D := (originPayCube K).image f \ L
  have h₂ : D⊆(n.divisors \ x.divisors) \ L := by
    intro d hd
    obtain ⟨hd,hl⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨_,hd,he⟩ := o.proper _ hs
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr
      ⟨hd,hn.ne'⟩,fun h=>he (Nat.mem_divisors.mp h).1⟩,hl⟩
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  apply le_trans (Nat.mul_le_mul_right _ (o.cut hL))
  apply le_trans _ (le_trans (Finset.sum_le_sum_of_subset h₂) h₁)
  rw [←smul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hd).1
  exact joint_value_dvd hu (mul_pos_of_step (Nat.pos_of_dvd_of_pos (o.proper _ hs).2.1 hn))
    (o.high _ hs) t

end A211384Rounding
#print axioms A211384Rounding.OriginCubeMap.cut
#print axioms A211384Rounding.OriginCubeMap.debt
