import A211384Track22FiniteRungSubset

/-!
# Bounding the collective contribution of the primes above a cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.rung_sub_pack {l : Finset Nat} (hl : l⊆z.primeFactors) (h : Prior n) (hp : IsPrime p) (hz : 27≤z) (hn : z≤n)
    (hs : SmallFour z) (hw : 0<w) (ht : ∀ r∈l,p^k*w<r) (ho : 2<p)
    (hd : u≤∏ s∈l,Q p (w*(z/s)))
    (hk : 0<k) (hh : a (z-1)^(m+1)<u^k) : RungPack z p k (m+1) := by
  by_contra! he
  let f := fun r=>w*(z/r)
  have h₁ : Set.InjOn f l := by
    intro i hi j hj hij
    have hh := Nat.mul_left_cancel hw hij
    apply Nat.mul_right_cancel (tie_mass_div (hl hi)).1
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hl hi)).2.1,hh,
      Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hl hj)).2.1]
  have hv : 1<p^k := Nat.one_lt_pow (by omega) (by omega)
  have hu := rung_sub_image hl hv hw (rung_sub_width hl (fun r hr=>Nat.lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ hw) (ht _ hr)) he)
  have hf' := fun r hr=>rung_power_upper h hp (by omega : 0<z) hn hs (hl hr) hw (ht r hr) ho
  have ht' := hu.roots (b:=1) (z:=z-1) hv (by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨Nat.mul_pos hw (tie_mass_div (hl hr)).1,(hf' r hr).2⟩)
    (by omega) (by omega) (by
      intro i hi j hj hij
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hj
      exact Nat.mul_pos hw (tie_mass_div (hl hr)).1)
  rw [show a 1=1 by decide,Nat.one_pow,Nat.mul_one,Finset.prod_image h₁] at ht'
  apply Nat.not_lt_of_ge _ hh
  apply Nat.le_trans (Nat.pow_le_pow_left hd _)
  rw [←Finset.prod_pow]
  exact Nat.le_trans (Finset.prod_le_prod' (fun r hr=>(hf' r hr).1)) ht'

end A211384Rounding
#print axioms A211384Rounding.Prior.rung_sub_pack
