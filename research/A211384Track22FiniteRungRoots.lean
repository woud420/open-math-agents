import A211384Track22OriginRungWide
import A211384Track22FiniteRungClash

/-!
# Keeping the square root term for every additional interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.rung_rest_roots (h : Prior n) (hp : IsPrime p) (hz : 27≤z) (hn : z≤n)
    (hs : SmallFour z) (ho : 2<p) (hk : 0<k)
    (he : ¬RungPack z p k (m+1)) :
    (∏ r∈rungRest p z k,Q p (z/r))^k*a (Nat.sqrt z)^m≤a (z-1)^(m+1) := by
  let l := rungRest p z k
  have hl : l⊆z.primeFactors := Finset.filter_subset _ _
  have ht : ∀ r∈l,p^k<r := fun r hr=>(Finset.mem_filter.mp hr).2
  let f := fun r=>1*(z/r)
  have h₁ : Set.InjOn f l := by
    intro i hi j hj hij
    have hh := Nat.mul_left_cancel (by decide : 0<1) hij
    apply Nat.mul_right_cancel (tie_mass_div (hl hi)).1
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hl hi)).2.1,hh,
      Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hl hj)).2.1]
  have hv : 1<p^k := Nat.one_lt_pow (by omega) (by omega)
  have hu := rung_sub_image hl hv (by decide : 0<1) (rung_sub_width hl ht he)
  have hf' := fun r hr=>rung_power_upper h hp (by omega : 0<z) hn hs (hl hr) (by decide : 0<1)
    (show p^k*1<r by rw [Nat.mul_one];exact ht _ hr) ho
  have ha : ∀ i∈l.image f,Removed (p^k) z i ∧ 0< i ∧ p^k*i≤z-1 := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    have ht' := ht r hr
    refine ⟨⟨r,prime_iff.mpr (Nat.mem_primeFactors.mp (hl hr)).1,by omega,?_⟩,
      Nat.mul_pos (by decide : 0<1) (tie_mass_div (hl hr)).1,(hf' r hr).2⟩
    unfold f
    rw [Nat.one_mul,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hl hr)).2.1]
  have ht' := hu.roots (b:=Nat.sqrt z) hv (fun i hi=>(ha _ hi).2) (by omega)
    (by have := Nat.sqrt_lt_self (by omega : 1<z);omega) (by
      intro i hi j hj hij
      have he := tie_gap_pair (by omega : 0<z) (ha _ hj).1 (ha _ hi).1 hij
      rw [Nat.mul_assoc] at he
      have hu := Nat.le_of_mul_le_mul_left he (by omega : 0<p^k)
      apply Nat.le_of_not_lt
      intro hg
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.sqrt_le _) hu)
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_trans hij hg) hg))
  rw [Finset.prod_image h₁] at ht'
  rw [←Finset.prod_pow]
  apply Nat.le_trans _ ht'
  exact Nat.mul_le_mul_right _ (Finset.prod_le_prod' (fun r hr=>by
    simpa only [f,Nat.one_mul] using (hf' r hr).1))

end A211384Rounding
#print axioms A211384Rounding.Prior.rung_rest_roots
