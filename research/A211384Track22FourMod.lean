import A211384Track22DyadicGap

/-!
# Modulus at a product of four primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


variable {s : Nat}

theorem four_upper (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hm : a (p*(q*(r*s)))≤b*modulus (p*(q*(r*s)))) :
    Q p (q*(r*s))≤b*(Q p (r*s)*(Q p (q*s)*Q p (q*r))) := by
  have h₀ := hp.large
  have h₁ := hq.large
  have h₂ := hr.large
  have h₃ := hs.large
  have hx := Nat.mul_pos (by omega : 0<r) (by omega : 0<s)
  have hy := Nat.mul_pos (by omega : 0<q) hx
  have hl : K p (q*(r*s))∣fee p [r*s,q*s,q*r] := by
    apply Classical.byContradiction
    intro he
    obtain ⟨t,u,ht,_,hu,hh⟩ := factor_missing hp hy he
    have hv := ht.large
    apply hh
    apply Nat.dvd_trans (residual_dvd ..)
    apply fee_dvd
    by_cases hd : t∣q
    · have := (hq.factors _ hd).resolve_left (by omega)
      subst t
      have := Nat.mul_left_cancel (by omega : 0<q) hu
      simp [←this]
    rcases prime_two_factors ht hr hs ((ht.coprime_of_not_dvd hd).dvd_of_dvd_mul_left
        (show t∣q*(r*s) from ⟨u,hu⟩)) with h|h
    · subst t
      rw [Nat.mul_left_comm q r] at hu
      have := Nat.mul_left_cancel (by omega : 0<r) hu
      simp [←this]
    subst t
    rw [Nat.mul_comm r s,Nat.mul_left_comm q s] at hu
    have := Nat.mul_left_cancel (by omega : 0<s) hu
    simp [←this]
  rw [fee_cons,fee_cons,fee_cons,fee_nil,Nat.mul_one] at hl
  have he := Nat.le_of_dvd (Nat.mul_pos (q_pos (by omega : 0<p) hx)
    (Nat.mul_pos (q_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<q) (by omega : 0<s)))
      (q_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<q) (by omega : 0<r))))) hl
  apply Nat.le_of_mul_le_mul_right _ (positive hy)
  rw [quot,Nat.mul_assoc]
  rw [←pitch h₀ hy] at hm
  exact Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he))

theorem HighAt.four_upper (hd : HighAt (p*(r*s)) d) (hp : IsPrime p) (hq : IsPrime q)
    (hr : IsPrime r) (hs : IsPrime s) (hl : q≤r) (hi : r≤s)
    (hm : a (p*(q*(r*s)))≤b*modulus (p*(q*(r*s)))) :
    Q p (q*(r*s))≤b*Q 2 d^(3*(p.log2+1)) := by
  have h₀ := hp.large
  have h₁ := hq.large
  have h₂ := hr.large
  have h₃ := hs.large
  have hh (v) (ht : 1<v) (hv : v≤r*s) : Q p v≤Q 2 d^(p.log2+1) :=
    dyadic_bound hd.best ht (Nat.mul_le_mul (Nat.log2_self_le (by omega)) hv)
      (Nat.le_of_lt Nat.lt_log2_self)
  have hx := Nat.mul_le_mul h₂ h₃
  have hy := Nat.mul_le_mul h₁ h₃
  have hz := Nat.mul_le_mul h₁ h₂
  apply Nat.le_trans (A211384Rounding.four_upper hp hq hr hs hm)
  rw [Nat.mul_comm 3,Nat.pow_mul,Nat.pow_succ',Nat.pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hh _ (by omega) (Nat.le_refl _))
    (Nat.mul_le_mul (hh _ (by omega) (Nat.mul_le_mul_right _ hl))
      (hh _ (by omega) (Nat.mul_le_mul hl hi))))

end A211384Rounding
#print axioms A211384Rounding.four_upper
#print axioms A211384Rounding.HighAt.four_upper
