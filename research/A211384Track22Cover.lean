import A211384Track22Opposite

/-!
# A single deletion that accounts for a full side modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem IsPrime.coprime_of_not_dvd (hp : IsPrime p) (h : ¬p∣d) :
    Nat.Coprime p d := by
  rcases hp.factors _ (Nat.gcd_dvd_left p d) with h₁|h₁
  · exact h₁
  have hh := Nat.gcd_dvd_right p d
  rw [h₁] at hh
  exact False.elim (h hh)

def cover (p r z : Nat) := ∀ d, 1<d → d∣z → p∣d ∨ r∣d

theorem covered_divisors (hp : IsPrime p) (hr : 0<r)
    (hc : cover p r (r*x)) (hl : i<p*(r*x)) (hd : i∣p*(r*x)) :
    i∣r*x ∨ i∣p*x := by
  obtain ⟨d,he⟩ := hd
  have hg : 1<d := by
    by_cases h : d=0
    · rw [h,Nat.mul_zero] at he
      omega
    by_cases h₁ : d=1
    · rw [h₁,Nat.mul_one] at he
      omega
    omega
  by_cases hh : p∣d
  · obtain ⟨c,hc'⟩ := hh
    rw [hc',Nat.mul_left_comm i p] at he
    exact Or.inl ⟨c,Nat.mul_left_cancel (by have := hp.large;omega) he⟩
  have ht := (hp.coprime_of_not_dvd hh).symm.dvd_of_dvd_mul_left
    (show d∣p*(r*x) by rw [he];exact Nat.dvd_mul_left ..)
  obtain ⟨c,he'⟩ := (hc d hg ht).resolve_left hh
  rw [he',Nat.mul_left_comm i r,Nat.mul_left_comm p r] at he
  exact Or.inr ⟨c,Nat.mul_left_cancel hr he⟩

theorem pitch_cover (hp : IsPrime p) (hr : 0<r) (hx : 0<x) (hc : cover p r (r*x)) :
    K p (r*x) ∣ residual (Q p x) (Q r x) := by
  apply Nat.dvd_of_mul_dvd_mul_right (positive (Nat.mul_pos hr hx))
  rw [pitch hp.large (Nat.mul_pos hr hx)]
  apply (part_spec _ _ _).mpr
  intro i _ hl hd
  rcases covered_divisors hp hr hc hl hd with hh|hh
  · exact Nat.dvd_trans (divides hh) (Nat.dvd_mul_left ..)
  apply Nat.dvd_trans (divides hh)
  rw [←quot p x,←quot r x,←Nat.mul_assoc]
  apply Nat.mul_dvd_mul_right
  exact (residual_spec (q_pos (by have := hp.large;omega) hx)).mp (Nat.dvd_refl _)

theorem reset_quotient (he : a (p*z)=modulus (p*z)) :
    Q p z=K p z := by rw [Q,K,he]

theorem Peak.collapse (h : Peak p q (r*x)) (hr : IsPrime r) (ho : p≠2 ∨ r≠2)
    (hx : 1<x) (hd : Q p (r*x) ∣ residual (Q p x) (Q r x)) :
    Q p x=Q p (r*x) ∧ Nat.Coprime (Q p x) (Q r x) ∧ ¬Q q (r*x) ∣ Q q x := by
  have hl := h.chain hr ho hx
  have hu := h.loss
  have hh := Nat.le_of_dvd (q_pos (by have := h.pair.left.large;omega : 0<p) (by omega : 0<x))
    (Nat.dvd_trans hd (residual_dvd ..))
  have he : Q p x=Q p (r*x) := by omega
  have hp := residual_mul (Q p x) (Q r x)
  have hpos : 0<residual (Q p x) (Q r x) := Nat.pos_of_mul_pos_right (by omega : 0<residual (Q p x) (Q r x)*Nat.gcd (Q p x) (Q r x))
  have hk := Nat.le_of_dvd hpos hd
  have hg := Nat.div_le_self (Q p x) (Nat.gcd (Q p x) (Q r x))
  have hr' : residual (Q p x) (Q r x)=Q p x := by unfold residual at *;omega
  rw [hr'] at hp
  have hg' : Nat.Coprime (Q p x) (Q r x) :=
    Nat.mul_left_cancel (by omega : 0<Q p x) (hp.trans (Nat.mul_one _).symm)
  exact ⟨he,hg',h.not_flat hr ho hx he hg'⟩

end A211384Rounding
#print axioms A211384Rounding.covered_divisors
#print axioms A211384Rounding.pitch_cover
#print axioms A211384Rounding.reset_quotient
#print axioms A211384Rounding.Peak.collapse
