import A211384Track22FiniteRungBand

/-!
# Overlapping intervals below the original base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.rung_band_roots (h : Prior n) (hp : IsPrime r) (hx : 1<x) (hn : r*x≤n)
    (hs : SmallFour (r*x)) (hk : 0<k) (hr : r≤v)
    (ht : rungStretch r k≤r*v) (he : ¬RungPanel x v (rungStretch r k) (m+1)) :
    rungLoss x r v^k*a (Nat.sqrt x)^m≤a (r*x-1)^(m+1) := by
  let l := rungBand x v
  let t := rungStretch r k
  have hv : 1<t := rung_stretch hp.large hk
  have hl : l⊆x.primeFactors := Finset.filter_subset _ _
  have hm := hp.large
  have hx' := lt_index hm (by omega : 0<x)
  let f := fun s=>1*(x/s)
  have h₁ : Set.InjOn f l := by
    intro i hi j hj hij
    have hh := Nat.mul_left_cancel (by decide : 0<1) hij
    apply Nat.mul_right_cancel (tie_mass_div (hl hi)).1
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hl hi)).2.1,hh,
      Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hl hj)).2.1]
  have hu := rung_sub_image hl hv (by decide : 0<1) (rung_band_width he)
  have ha : ∀ i∈l.image f,Removed r x i ∧ 1< i ∧ t*i≤r*x-1 := by
    intro i hi
    obtain ⟨s,hu,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h₀,hv⟩ := Finset.mem_filter.mp hu
    have hh := (tie_mass_div h₀).1
    obtain ⟨hs',hd,_⟩ := Nat.mem_primeFactors.mp h₀
    have he := Nat.mul_div_cancel' hd
    have h₂ : 1<x/s := by
      by_contra! hh'
      have h₃ : x=s := by rw [show x/s=1 by omega,Nat.mul_one] at he;exact he.symm
      exact (small_four_not_prime hp (by omega) hs).2 (by rwa [h₃,prime_iff])
    have he' := Nat.mul_lt_mul_of_pos_right
      (Nat.lt_of_le_of_lt ht (Nat.mul_lt_mul_of_pos_left hv (by omega : 0<r))) hh
    rw [Nat.mul_assoc r,he] at he'
    unfold f t
    rw [Nat.one_mul]
    exact ⟨⟨s,prime_iff.mpr hs',by omega,he.symm⟩,h₂,by omega⟩
  have ht' := hu.roots (b:=Nat.sqrt x) (z:=r*x-1) hv
    (fun i hi=>⟨Nat.zero_lt_of_lt (ha _ hi).2.1,(ha _ hi).2.2⟩) (by omega)
    (by have := Nat.sqrt_lt_self hx;omega) (by
      intro i hi j hj hij
      have he := tie_gap_pair (by omega : 0<x) (ha _ hj).1 (ha _ hi).1 hij
      rw [Nat.mul_assoc] at he
      have hu := Nat.le_of_mul_le_mul_left he (by omega : 0<r)
      apply Nat.le_of_not_lt
      intro hg
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.sqrt_le _) hu)
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_trans hij hg) hg))
  rw [Finset.prod_image h₁] at ht'
  unfold rungLoss
  rw [←Finset.prod_pow]
  apply Nat.le_trans _ ht'
  apply Nat.mul_le_mul_right
  refine Finset.prod_le_prod' (fun s hs=>?_)
  have hi := (ha _ (Finset.mem_image_of_mem f hs)).2
  have hg := h.rung_stretch_cost (k:=k) hp hi.1 (by change t*f s<n;omega)
  simpa only [f,Nat.one_mul] using hg

end A211384Rounding
#print axioms A211384Rounding.Prior.rung_band_roots
