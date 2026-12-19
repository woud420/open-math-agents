import A211384Track22BendSplit

/-!
# A prime that divides a term quotient has a source among greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def multiplier (n : Nat) := a n / modulus n

theorem multiplier_eq (hn : 0<n) : multiplier n * modulus n = a n := by
  apply Nat.div_mul_cancel
  by_cases ht : 3≤n
  · exact modulus_dvd ht
  have : n=1 ∨ n=2 := by omega
  rcases this with rfl|rfl <;> decide +kernel

theorem origin_at (hn : 0<n) (ht : IsPrime t) (hd : t∣a n)
    (hm : ∀ i, 0<i → i<n → i∣n → t∣a n/a i) : t∣multiplier n := by
  have hh : modulus n∣a n/t := by
    apply (part_spec _ _ _).mpr
    intro i hi hl hv
    apply Nat.dvd_of_mul_dvd_mul_left (by have := ht.large;omega : 0<t)
    rw [Nat.mul_div_cancel' hd]
    have h := Nat.mul_dvd_mul_right (hm i hi hl hv) (a i)
    rwa [Nat.div_mul_cancel (divides hv)] at h
  apply Nat.dvd_of_mul_dvd_mul_right (modulus_pos n)
  rw [multiplier_eq hn]
  have := Nat.mul_dvd_mul_left t hh
  rwa [Nat.mul_div_cancel' hd] at this

theorem source_exists (hn : 0<n) (ht : IsPrime t) (hd : t∣a n) :
    ∃ i, 1<i ∧ i∣n ∧ ¬t∣a n/a i ∧ t∣multiplier i := by
  let P := fun i => 0<i ∧ i∣n ∧ ¬t∣a n/a i
  have hp : P n := by
    refine ⟨hn,Nat.dvd_refl _,?_⟩
    rw [Nat.div_self (positive hn)]
    intro h
    have := Nat.eq_one_of_dvd_one h
    have := ht.large
    omega
  obtain ⟨i,⟨hi,hv,hw⟩,hm⟩ := least_of_exists (P:=P) ⟨n,hp⟩
  have hi' : t∣a i :=
    (ht.coprime_of_not_dvd hw).dvd_of_dvd_mul_left (by rw [Nat.div_mul_cancel (divides hv)];exact hd)
  have he : i≠1 := by
    intro he
    rw [he,show a 1=1 by decide] at hi'
    have := Nat.eq_one_of_dvd_one hi'
    have := ht.large
    omega
  refine ⟨i,by omega,hv,hw,origin_at hi ht hi' ?_⟩
  intro j hj hl hj'
  have h₁ := Nat.dvd_trans hj' hv
  have h₂ := Classical.byContradiction fun h => hm j hl ⟨hj,h₁,h⟩
  apply (ht.coprime_of_not_dvd hw).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_right (positive hj)
  rw [Nat.mul_assoc,Nat.div_mul_cancel (divides hj'),Nat.div_mul_cancel (divides hv)]
  have h₃ := Nat.mul_dvd_mul_right h₂ (a j)
  rwa [Nat.div_mul_cancel (divides h₁)] at h₃

end A211384Rounding
#print axioms A211384Rounding.multiplier_eq
#print axioms A211384Rounding.origin_at
#print axioms A211384Rounding.source_exists
