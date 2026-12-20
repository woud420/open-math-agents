import A211384Track22FiniteGreedyOriginTowerSplit

/-!
# Bounded prime support forces a power-sized shared earlier greedy factor without a width assumption
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_tower_big (hx : 0<x) (hy : 0<y) (hh : y<x^2)
    (hs : x.primeFactors.card≤s) :
    ∃ t∈x.primeFactors,y<(t^x.factorization t)^(2*s) := by
  have h₀ : x.primeFactors.Nonempty := by
    by_contra! he
    have hv := Nat.prod_primeFactors_pow_factorization hx.ne'
    rw [he,Finset.prod_empty] at hv
    rw [hv,Nat.one_pow] at hh
    omega
  obtain ⟨t,ht,he⟩ := Finset.exists_max_image x.primeFactors
    (fun t=>t^x.factorization t) h₀
  have hv := Finset.prod_le_prod' he
  rw [←Nat.prod_primeFactors_pow_factorization hx.ne',Finset.prod_const] at hv
  have hu := ((Nat.mem_primeFactors.mp ht).1).pos
  refine ⟨t,ht,lt_of_lt_of_le hh ?_⟩
  rw [Nat.mul_comm 2,Nat.pow_mul]
  exact Nat.pow_le_pow_left (le_trans hv (Nat.pow_le_pow_right (Nat.pow_pos hu) hs)) _

theorem origin_tower_mass (hx : 0<x) (hy : 1<y) (hc : 0<c)
    (hh : y<2*x) (he : (2*c)^2≤y) (hs : (residual x c).primeFactors.card≤s) :
    ∃ t w, IsPrime t ∧ t^w∣residual x c ∧ y<(t^w)^(2*s) := by
  have h₀ := Nat.pos_of_dvd_of_pos (residual_dvd x c) hx
  have h₁ := Nat.le_of_dvd (Nat.mul_pos h₀ hc)
    ((residual_spec hx (v:=c)).mp (Nat.dvd_refl _))
  have h₂ : y<residual x c^2 := by
    by_contra! h₂
    have h₃ := Nat.pow_lt_pow_left (lt_of_lt_of_le hh (Nat.mul_le_mul_left 2 h₁)) (by decide : 2≠0)
    rw [Nat.mul_left_comm 2,Nat.mul_pow] at h₃
    apply Nat.not_lt_of_ge _ h₃
    rw [Nat.pow_two y]
    exact Nat.mul_le_mul h₂ he
  obtain ⟨t,ht,hm⟩ := origin_tower_big h₀ (Nat.zero_lt_of_lt hy) h₂ hs
  have ht' := (Nat.mem_primeFactors.mp ht).1
  exact ⟨t,_,prime_iff.mpr ht',(ht'.pow_dvd_iff_le_factorization h₀.ne').mpr (Nat.le_refl _),hm⟩

end A211384Rounding
#print axioms A211384Rounding.origin_tower_big
#print axioms A211384Rounding.origin_tower_mass
