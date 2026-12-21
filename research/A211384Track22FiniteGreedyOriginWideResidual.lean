import A211384Track22FiniteGreedyOriginWideSchedule

/-!
# The exact residual left outside any family of short prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originWideRemainder (p z : Nat) (S : Finset Nat) :=
  A211384Rounding.residual (Q p z) (∏ r∈S,cofaceFree p z (z/r))

theorem origin_wide_cover (hp : IsPrime p) (hz : 0<z) (ha : a (p*z)=modulus (p*z))
    (S : Finset Nat) (hb : ∀ r∈z.primeFactors,r≠p → r∉S → cofaceFree p z (z/r)∣b) :
    originWideRemainder p z S ∣ b := by
  have hp' := Nat.zero_lt_of_lt hp.large
  rw [originWideRemainder,residual_spec (q_pos hp' hz),Q,ha]
  change K p z∣_
  by_contra hn
  obtain ⟨r,x,hr,he,hd,hl⟩ := factor_missing hp hz hn
  have hi := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,show r∣z from ⟨x,hd⟩,hz.ne'⟩
  have ht : cofaceFree p z (z/r)=A211384Rounding.residual (Q p x) (Q r x) := by
    have hx : 0<x := Nat.pos_of_mul_pos_left (hd ▸ hz : 0<r*x)
    rw [hd,Nat.mul_div_cancel_left x (Nat.zero_lt_of_lt hr.large),coface_free_eq hp' hx]
  rw [←ht] at hl
  by_cases hs : r∈S
  · exact hl (Nat.dvd_mul_left_of_dvd (Finset.dvd_prod_of_mem _ hs) _)
  exact hl (Nat.dvd_mul_right_of_dvd (hb r hi he hs) _)

theorem origin_wide_residual (hp : 0<p) (hz : 0<z)
    (S : Finset Nat) (hs : S⊆z.primeFactors) :
    Q p z*(∏ r∈S,a (z/r))≤
      originWideRemainder p z S*(∏ r∈S,originShortTerm p z r) := by
  let f := fun r=>cofaceFree p z (z/r)
  have h₁ : 0<∏ r∈S,f r := Finset.prod_pos fun _ hr=>coface_free_pos hp (tie_mass_div (hs hr)).1
  have h₂ : Q p z≤originWideRemainder p z S*(∏ r∈S,f r) := by
    apply Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hp hz)) h₁)
    exact (residual_spec (q_pos hp hz)).mp (Nat.dvd_refl _)
  apply le_trans (Nat.mul_le_mul_right _ h₂)
  rw [Nat.mul_assoc,←Finset.prod_mul_distrib]
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod'
  intro r hr
  have hd := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hs hr)).2.1
  have ht := (tie_mass_div (hs hr)).1
  have h₃ : f r=A211384Rounding.residual (Q p (z/r)) (Q r (z/r)) := by
    unfold f
    conv_lhs =>
      arg 2
      rw [←hd]
    exact coface_free_eq hp ht
  rw [h₃,originShortTerm]
  by_cases he : r=p
  · subst r
    rw [if_pos rfl,residual,Nat.gcd_self,Nat.div_self (q_pos hp ht),Nat.one_mul]
  rw [if_neg he,←quot p]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (q_pos hp ht) (residual_dvd ..))

end A211384Rounding
#print axioms A211384Rounding.origin_wide_cover
#print axioms A211384Rounding.origin_wide_residual
