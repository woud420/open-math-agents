import A211384Track22FiniteSpanRiseWidth

/-!
# Retaining the lower endpoint in every colour but one
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem span_rise_front_cost (hp : 1<p) (hz : 27≤z)
    (hl : ∀ r∈rungFront p z k,p<r) (hw : ScaleWidth p (rungFront p z k) (m+1)) :
    rungPaid p z k*a (Nat.sqrt z)^m≤a (z-1)^(m+1) := by
  let l := rungFront p z k
  have ht : l⊆z.primeFactors := Finset.filter_subset _ _
  let f := fun r=>1*(z/r)
  have h₁ : Set.InjOn f l := by
    intro i hi j hj hij
    have hh := Nat.mul_left_cancel (by decide : 0<1) hij
    apply Nat.mul_right_cancel (tie_mass_div (ht hi)).1
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (ht hi)).2.1,hh,
      Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (ht hj)).2.1]
  have ha : ∀ i∈l.image f,Removed p z i ∧ 0< i ∧ p*i≤z-1 := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    have he := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (ht hr)).2.1
    have h₂ := hl r hr
    have hh := (tie_mass_div (ht hr)).1
    have hv := Nat.mul_lt_mul_of_pos_right h₂ hh
    unfold f
    rw [Nat.one_mul]
    exact ⟨⟨r,prime_iff.mpr (Nat.mem_primeFactors.mp (ht hr)).1,by omega,he.symm⟩,hh,by omega⟩
  have hv := rung_sub_image ht hp (by decide : 0<1) hw
  have ht' := hv.roots (k:=m) (b:=Nat.sqrt z) hp (fun i hi=>(ha _ hi).2) (by omega)
    (by have := Nat.sqrt_lt_self (by omega : 1<z);omega) (by
      intro i hi j hj hij
      have he := tie_gap_pair (by omega : 0<z) (ha _ hj).1 (ha _ hi).1 hij
      rw [Nat.mul_assoc] at he
      have hu := Nat.le_of_mul_le_mul_left he (by omega : 0<p)
      apply Nat.le_of_not_lt
      intro hg
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.sqrt_le _) hu)
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_trans hij hg) hg))
  rw [Finset.prod_image h₁] at ht'
  simpa only [f,Nat.one_mul,l,rungPaid] using ht'

end A211384Rounding
#print axioms A211384Rounding.span_rise_front_cost
