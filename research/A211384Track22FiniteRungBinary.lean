import A211384Track22FiniteRungPackSide
import A211384Track22Dyadic

/-!
# Overlapping doubling intervals at odd multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.rung_pack_binary (h : Prior n) (hz : 27≤z) (hn : z≤n)
    (hs : SmallFour z) (hw : 0<w) (ht : ∀ r∈z.primeFactors,2^(k+1)*w<r)
    (hf : ∀ b, RungCover z (2*w) b → u*a (w*z)∣b)
    (hk : 0<k) (hh : a (z-1)^(m+1)<u^k) : RungPack z 2 (k+1) (m+1) := by
  by_contra! he
  have hd := rung_lower_quot (by omega : 0<z) (by omega) hw hf (u:=u) rfl
  let f := fun r=>w*(z/r)
  have h₁ : Set.InjOn f z.primeFactors := by
    intro i hi j hj hij
    have hh := Nat.mul_left_cancel hw hij
    apply Nat.mul_right_cancel (tie_mass_div hi).1
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hi).2.1,hh,
      Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hj).2.1]
  have hv : 1<2^(k+1) := Nat.one_lt_pow (by omega) (by omega)
  have hu := rung_width_image hv hw (rung_width (fun r hr=>Nat.lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ hw) (ht _ hr)) he)
  have hf' : ∀ r∈z.primeFactors, Q 2 (f r)^k≤Q (2^(k+1)) (f r) ∧
      2^(k+1)*f r≤z-1 := by
    intro r hr
    have hr' := rung_delete_gt (by omega : 0<z) hs hr
    have hi : 1<f r := Nat.lt_of_lt_of_le hr' (Nat.le_mul_of_pos_left _ hw)
    have hh := Nat.mul_lt_mul_of_pos_right (ht _ hr) (by omega : 0<z/r)
    rw [Nat.mul_assoc,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1] at hh
    change 2^(k+1)*f r<z at hh
    refine ⟨?_,by omega⟩
    have hg := h.repeat_odd hi (by decide : 0<1) (by decide)
      (m:=k) (v:=2^(k+1)*f r) (by rw [Nat.pow_succ, Nat.mul_assoc,show (1:Nat)+1=2 by decide];omega) (by omega)
    rw [Nat.one_mul,←quot (2^(k+1))] at hg
    exact Nat.le_of_mul_le_mul_right hg (positive (by omega))
  have ht' := hu.roots (b:=1) (z:=z-1) hv (by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨Nat.mul_pos hw (tie_mass_div hr).1,(hf' r hr).2⟩)
    (by omega) (by omega) (by
      intro i hi j hj hij
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hj
      exact Nat.mul_pos hw (tie_mass_div hr).1)
  rw [show a 1=1 by decide,Nat.one_pow,Nat.mul_one,Finset.prod_image h₁] at ht'
  apply Nat.not_lt_of_ge _ hh
  apply Nat.le_trans (Nat.pow_le_pow_left hd _)
  rw [←Finset.prod_pow]
  exact Nat.le_trans (Finset.prod_le_prod' (fun r hr=>(hf' r hr).1)) ht'

end A211384Rounding
#print axioms A211384Rounding.Prior.rung_pack_binary
