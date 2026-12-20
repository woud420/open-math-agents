import A211384Track22FiniteGreedyOriginRetainReflect

/-!
# The return requires a large upper multiplier at a second-order deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginExcursion (p z d k s : Nat) :=
  ∃ j,CornerIndex z j ∧ ¬p∣z/j ∧ z/j<(k^s)^2 ∧ d*multiplier (p*j)<multiplier (p*p*j) ∧
    ∃ r∈(z/j).primeFactors,∃ t∈(z/j).primeFactors,r≠t ∧ r<k ∧ t<k

theorem origin_caps_distinct (hz : 0<z) (hi : i∈originCaps p z)
    (hu : u∈originCaps p z) (he : i≠u) : z/i≠z/u := by
  have hv := ((origin_caps_iff hz).mp hi).1.1.complement
  have hw := ((origin_caps_iff hz).mp hu).1.1.complement
  intro h
  apply he
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hv.1)
  rw [hv.2.2,h,hw.2.2]

theorem origin_inner_digit (hz : 0<z) (hi : i∈originCaps p z)
    (hu : u∈originCaps p z) (he : i≠u) (hj : j∈originRows p i)
    (hv : j∈originLocal p u k) :
    z/i∈(z/j).primeFactors ∧ z/i<k ∧ j∈originLayer u k := by
  have hi' := ((origin_caps_iff hz).mp hi).1
  have hu' := ((origin_caps_iff hz).mp hu).1
  have ht := origin_caps_distinct hz hi hu he
  have hd := Nat.div_dvd_div_left hi'.1.2.2 ((origin_rows_iff hi'.1.1).mp hj).1
  have hw := (prime_iff.mp hi'.2)
  have hp := Nat.pos_of_dvd_of_pos
    (show z/j∣z from Nat.div_dvd_of_dvd (Nat.dvd_trans
      ((origin_rows_iff hi'.1.1).mp hj).1 hi'.1.2.2)) hz
  have hn : ¬z/i∣z/u := fun h=>ht ((hu'.2.factors _ h).resolve_left hw.ne_one)
  have h₀ : j∈originLayer u k := ((Finset.mem_inter.mp
    ((Finset.mem_insert.mp hv).resolve_left (fun h=>hn (by rwa [h] at hd))))).2
  have h₁ := (origin_layer_row hu'.1.1 h₀).2.2
  have h₂ : z/j=z/u*(u/j) := by
    apply Nat.eq_of_mul_eq_mul_right (origin_rows_pos hj)
    rw [Nat.div_mul_cancel (Nat.dvd_trans h₁ hu'.1.2.2),Nat.mul_assoc,
      Nat.div_mul_cancel h₁,Nat.div_mul_cancel hu'.1.2.2]
  rw [h₂] at hd
  have h₃ := (hw.dvd_mul.mp hd).resolve_left hn
  have h₄ := Nat.mem_primeFactors.mpr
    ⟨hw,Nat.dvd_trans h₃ (Nat.div_dvd_of_dvd h₁),hu'.1.1.ne'⟩
  have hx := (Finset.mem_filter.mp h₀).2 _ h₄
  have h₅ := Nat.div_pos (Nat.le_of_dvd hu'.1.1 h₁) (origin_rows_pos hj)
  have h₆ := (hw.pow_dvd_iff_le_factorization h₅.ne').mp
    (show (z/i)^1∣u/j by rwa [pow_one])
  exact ⟨Nat.mem_primeFactors.mpr ⟨hw,by rw [h₂];exact hd,hp.ne'⟩,
    lt_of_le_of_lt (Nat.le_self_pow (by omega) _) hx,h₀⟩

end A211384Rounding
#print axioms A211384Rounding.origin_inner_digit
