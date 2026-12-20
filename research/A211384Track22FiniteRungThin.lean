import A211384Track22FiniteRungBandPeak

/-!
# A separated initial segment costs at most one power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem rung_thin_cost (hp : 1<r) (hx : 1<x)
    (hl : ∀ s∈rungFront r x k,r<s)
    (hw : ScaleWidth r (rungFront r x k) 1) :
    rungPaid r x k≤a (r*x-1) := by
  let l := rungFront r x k
  have hh := lt_index hp (by omega : 0<x)
  have ht : l⊆x.primeFactors := Finset.filter_subset _ _
  let f := fun s=>1*(x/s)
  have h₁ : Set.InjOn f l := by
    intro i hi j hj hij
    have hu := Nat.mul_left_cancel (by decide : 0<1) hij
    apply Nat.mul_right_cancel (tie_mass_div (ht hi)).1
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (ht hi)).2.1,hu,
      Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (ht hj)).2.1]
  have ha : ∀ i∈l.image f, 0< i ∧ r*i≤r*x-1 := by
    intro i hi
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hi
    have he := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (ht hs)).2.1
    have hu := (tie_mass_div (ht hs)).1
    have hv := Nat.mul_lt_mul_of_pos_right (hl s hs) hu
    unfold f
    rw [Nat.one_mul]
    exact ⟨hu,by omega⟩
  have hv := rung_sub_image ht hp (by decide : 0<1) hw
  have ht' := hv.roots (k:=0) (b:=1) (z:=r*x-1) hp ha (by omega) (by omega)
    (fun _ _ j hj _=>(ha _ hj).1)
  rw [Finset.prod_image h₁,Nat.pow_zero,Nat.mul_one,show 0+1=1 by decide,Nat.pow_one] at ht'
  simpa only [l,f,Nat.one_mul,rungPaid] using ht'

theorem TieLeast.rung_front (h : TieLeast r (r*x)) :
    ∀ s∈rungFront r x k,r<s := by
  intro s hs
  obtain ⟨hs,_,hh⟩ := Finset.mem_filter.mp hs
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hs
  exact lt_of_le_of_ne (h.2 s ⟨prime_iff.mpr hp,Nat.dvd_mul_left_of_dvd hd _⟩) hh.symm

end A211384Rounding
#print axioms A211384Rounding.rung_thin_cost
#print axioms A211384Rounding.TieLeast.rung_front
