import A211384Track22FiniteSpanRiseJoint

/-!
# A bound on the total cost of an arbitrary collection of smaller deletions
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem span_rise_front (hp : 1<p) (hz : 27≤z) (hm : 0<m)
    (hl : ∀ r∈rungFront p z u,p<r) (hw : ScaleWidth p (rungFront p z u) m) :
    rungPaid p z u≤a (z-1)^m := by
  let l := rungFront p z u
  have ht : l⊆z.primeFactors := Finset.filter_subset _ _
  let f := fun r=>1*(z/r)
  have h₁ : Set.InjOn f l := by
    intro i hi j hj hij
    have hh := Nat.mul_left_cancel (by decide : 0<1) hij
    apply Nat.mul_right_cancel (tie_mass_div (ht hi)).1
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (ht hi)).2.1,hh,
      Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (ht hj)).2.1]
  have ha : ∀ i∈l.image f,0< i ∧ p*i≤z-1 := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    have he := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (ht hr)).2.1
    have hh := (tie_mass_div (ht hr)).1
    have hv := Nat.mul_lt_mul_of_pos_right (hl r hr) hh
    unfold f
    rw [Nat.one_mul]
    exact ⟨hh,by omega⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have hv := rung_sub_image ht hp (by decide : 0<1) hw
  have ht' := hv.roots (b:=1) (z:=z-1) hp ha (by omega) (by omega)
    (fun _ _ j hj _=>(ha j hj).1)
  rw [Finset.prod_image h₁] at ht'
  simpa only [f,Nat.one_mul,l,rungPaid,show a 1=1 by decide,Nat.one_pow,Nat.mul_one] using ht'

end A211384Rounding
#print axioms A211384Rounding.span_rise_front
