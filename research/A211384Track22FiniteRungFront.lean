import A211384Track22FiniteRungEarly

/-!
# Bounding all smaller prime deletions in two disjoint groups
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def rungFront (p z k : Nat) :=
  z.primeFactors.filter (fun r=>r≤p^k ∧ r≠p)

def rungPaid (p z k : Nat) :=
  ∏ r∈rungFront p z k,Q p (z/r)

theorem rung_paid_pos (hp : 0<p) : 0<rungPaid p z k :=
  Finset.prod_pos (fun _ hr=>q_pos hp (tie_mass_div (Finset.mem_filter.mp hr).1).1)

theorem rung_front_paid (p z k : Nat) : RungEarly p z k (rungPaid p z k) := by
  intro r hr hv hn
  have hm := Finset.dvd_prod_of_mem (fun r=>Q p (z/r))
    (show r∈rungFront p z k from Finset.mem_filter.mpr ⟨hr,hv,hn⟩)
  rw [←quot]
  exact Nat.mul_dvd_mul hm (divides (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hr).2.1))

theorem rung_front_cost (hp : 1<p) (hz : 27≤z)
    (hl : ∀ r∈rungFront p z k,p<r) (hw : ScaleWidth p (rungFront p z k) 2) :
    rungPaid p z k*a (Nat.sqrt z)≤a (z-1)^2 := by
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
  have ht' := hv.roots (k:=1) (b:=Nat.sqrt z) hp (fun i hi=>(ha _ hi).2) (by omega)
    (by have := Nat.sqrt_lt_self (by omega : 1<z);omega) (by
      intro i hi j hj hij
      have he := tie_gap_pair (by omega : 0<z) (ha _ hj).1 (ha _ hi).1 hij
      rw [Nat.mul_assoc] at he
      have hu := Nat.le_of_mul_le_mul_left he (by omega : 0<p)
      apply Nat.le_of_not_lt
      intro hg
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.sqrt_le _) hu)
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_trans hij hg) hg))
  rw [Finset.prod_image h₁,Nat.pow_one] at ht'
  simpa only [f,Nat.one_mul,l,rungPaid,show 1+1=2 by rfl] using ht'

end A211384Rounding
#print axioms A211384Rounding.rung_paid_pos
#print axioms A211384Rounding.rung_front_paid
#print axioms A211384Rounding.rung_front_cost
