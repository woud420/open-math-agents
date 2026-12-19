import A211384Track22FourOddLeast

/-!
# Two deletion costs for a product supported at three distinct primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fo_two_upper (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hrest : ∀ s, IsPrime s → s∣x → s=p ∨ s=q ∨ s=r)
    (hm : a (p*(q*(r*x)))≤b*modulus (p*(q*(r*x)))) :
    Q p (q*(r*x))≤b*(Q p (r*x)*Q p (q*x)) := by
  have h₀ := hp.large
  have h₁ := hq.large
  have h₂ := hr.large
  have hy := Nat.mul_pos (by omega : 0<q) (Nat.mul_pos (by omega : 0<r) hx)
  have hl : K p (q*(r*x))∣fee p [r*x,q*x] := by
    apply Classical.byContradiction
    intro he
    obtain ⟨t,u,ht,hn,hu,hh⟩ := factor_missing hp hy he
    have hv := ht.large
    apply hh
    apply Nat.dvd_trans (residual_dvd ..)
    apply fee_dvd
    by_cases hd : t∣q
    · have := (hq.factors _ hd).resolve_left (by omega)
      subst t
      have := Nat.mul_left_cancel (by omega : 0<q) hu
      simp [←this]
    have hw : t∣r*x := (ht.coprime_of_not_dvd hd).dvd_of_dvd_mul_left ⟨u,hu⟩
    have hj : t=r := by
      by_cases hs : t∣r
      · exact (hr.factors _ hs).resolve_left (by omega)
      rcases hrest t ht ((ht.coprime_of_not_dvd hs).dvd_of_dvd_mul_left hw) with hf|hf|hf
      · omega
      · exact False.elim (hd (by rw [hf];exact Nat.dvd_refl _))
      exact hf
    subst t
    rw [Nat.mul_left_comm q r] at hu
    have := Nat.mul_left_cancel (by omega : 0<r) hu
    simp [←this]
  rw [fee_cons,fee_cons,fee_nil,Nat.mul_one] at hl
  have he := Nat.le_of_dvd (Nat.mul_pos (q_pos (by omega : 0<p)
    (Nat.mul_pos (by omega : 0<r) hx)) (q_pos (by omega : 0<p)
      (Nat.mul_pos (by omega : 0<q) hx))) hl
  apply Nat.le_of_mul_le_mul_right _ (positive hy)
  rw [quot,Nat.mul_assoc]
  rw [←pitch h₀ hy] at hm
  exact Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he))

end A211384Rounding
#print axioms A211384Rounding.fo_two_upper
