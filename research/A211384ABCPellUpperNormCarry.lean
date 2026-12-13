import A211384ABCPellUpperNormMod

/-!
# A quadratic divisible by the cube of the common factor

On the tangent chart x=3jt, x−ah=gq. The cubic supplies the first
congruence. Subtracting a multiple of that congruence twice lifts
the divisibility of the quadratic to g³.
-/

namespace A211384ABC.UpperSlope

set_option maxHeartbeats 2500000

def Q (a b z p h w q : ℤ) : ℤ :=
  qa b*h^2+qb a b z*h*w+qc a b z*w^2+9*p*b^3*q

theorem tangent_carry {a b z p h q g w : ℤ} (hw : w=q*g)
    (he : g*(z*h^3-3*a^2*h^2*w-3*a*h*w^2-w^3)=
      3*p*(b*h^2+p*q-2*a*h*w-w^2)) :
    g^3 ∣ 3*p^3*Q a b z p h w q := by
  let R := z*h^3-3*a^2*h^2*w-3*a*h*w^2-w^3
  let J := b*h^2+p*q
  let T := 3*b^2*(b*R+p*q*z*h)-p*q^2*(z-3*a*b)^2*g
  have h₀ : g*T=p*Q a b z p h w q := by
    unfold Q qa qb qc T R
    rw [hw] at *
    linear_combination 3*b^3*he
  have h₁ : g ∣ 3*p*J := by
    refine ⟨R+6*p*a*h*q+3*p*q^2*g,?_⟩
    unfold R J
    rw [hw] at *
    linear_combination -he
  have h₂ : g^2 ∣ p*T-g*J*(b*z^2*h^2-p*q*(z-3*a*b)^2) := by
    refine ⟨-3*g*h^2*a*b^2*q^2*z-3*g*b^3*p*q^3-g^2*h*b^2*q^3*z-
      9*h*a*b^3*p*q^2+3*h*b^2*p*q^2*z-3*h^3*a^2*b^2*q*z,?_⟩
    unfold T R J
    rw [hw] at *
    linear_combination -b^2*z*h*he
  have h₃ : g^2 ∣ 3*p^2*T := by
    have hh₁ := mul_dvd_mul (dvd_refl g) h₁
    rw [←sq] at hh₁
    convert dvd_add (dvd_mul_of_dvd_right h₂ (3*p))
      (dvd_mul_of_dvd_left hh₁ (b*z^2*h^2-p*q*(z-3*a*b)^2)) using 1
    all_goals ring
  rw [show 3*p^3*Q a b z p h w q=g*(3*p^2*T) by linear_combination -3*p^2*h₀,
    pow_succ' g 2]
  exact mul_dvd_mul (dvd_refl g) h₃

theorem coefficient_bound {a b z N : ℤ} (hn : 100≤N)
    (ha : |a|≤N) (hb : |b|≤N) (hz : |z|≤N) :
    |qa b|≤9*N^4 ∧ |qb a b z|≤21*N^4 ∧ |qc a b z|≤25*N^4 := by
  have hn₀ : 0<N := by omega
  have h₁ : |qa b|≤9*N^4 := by
    unfold qa
    rw [abs_mul,abs_pow,abs_of_pos (by decide : 0<(9:ℤ))]
    gcongr
  have h₂ : |qb a b z|≤21*N^4 := by
    have h₄ : |z-6*a*b|≤7*N^2 := by
      apply (abs_sub ..).trans
      rw [abs_mul,abs_mul,abs_of_pos (by decide : 0<(6:ℤ))]
      calc
        _ ≤ N+6*N*N := by gcongr
        _ ≤ _ := by nlinarith
    unfold qb
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by decide : 0<(3:ℤ))]
    calc
      _ ≤ 3*N^2*(7*N^2) := by gcongr
      _ = _ := by ring
  have h₃ : |qc a b z|≤25*N^4 := by
    have h₄ : |z-3*a*b|≤4*N^2 := by
      apply (abs_sub ..).trans
      rw [abs_mul,abs_mul,abs_of_pos (by decide : 0<(3:ℤ))]
      calc
        _ ≤ N+3*N*N := by gcongr
        _ ≤ _ := by nlinarith
    unfold qc
    apply (abs_sub ..).trans
    rw [abs_mul,abs_neg,abs_pow,abs_pow,abs_of_pos (by decide : 0<(9:ℤ))]
    calc
      _ ≤ 9*N^4+(4*N^2)^2 := by
        have : |b|^3≤N^4 := (pow_le_pow_left₀ (abs_nonneg _) hb 3).trans
          (pow_le_pow_right₀ (by omega) (by decide))
        gcongr
      _ = _ := by ring
  exact ⟨h₁,h₂,h₃⟩

theorem bounded_Q {a b z p h q g w N : ℤ} (hn : 100≤N) (hh : 0<h) (hg : 0<g)
    (ha : |a|≤N) (hb : |b|≤N) (hz : |z|≤N) (hp : |p|≤N)
    (hw : |w|≤N*h) (hq : |q| * g≤N*h) :
    |3*p^3*Q a b z p h w q|≤N^12*h^2 := by
  have hn₀ : 0<N := by omega
  have h₀ : |q|≤N*h := (le_mul_of_one_le_right (abs_nonneg _) hg).trans hq
  obtain ⟨h₁,h₂,h₃⟩ := coefficient_bound hn ha hb hz
  have h₄ : |Q a b z p h w q| ≤ 64*N^6*h^2 := by
    unfold Q
    apply (abs_add_le ..).trans
    refine le_trans (add_le_add_left (abs_add_le _ _) _) ?_
    refine le_trans (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) ?_
    simp only [abs_mul,abs_pow,abs_of_pos hh,abs_of_pos (by decide : 0<(9:ℤ))]
    calc
      _ ≤ 9*N^4*h^2+21*N^4*h*(N*h)+25*N^4*(N*h)^2+9*N*N^3*(N*h) := by gcongr
      _ = 9*N^4*h^2+21*N^5*h^2+25*N^6*h^2+9*N^5*h := by ring
      _ ≤ 9*N^6*h^2+21*N^6*h^2+25*N^6*h^2+9*N^6*h^2 := by
        have := le_self_pow₀ (by omega : 1≤h) (by decide : 2≠0)
        gcongr <;> omega
      _ = _ := by ring
  rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by decide : 0<(3:ℤ))]
  calc
    _ ≤ 3*N^3*(64*N^6*h^2) := by gcongr
    _ = 192*N^9*h^2 := by ring
    _ ≤ N^3*N^9*h^2 := by
      gcongr
      nlinarith only [hn,pow_le_pow_right₀ (by omega : 1≤N) (by decide : 2≤3)]
    _ = _ := by ring

end A211384ABC.UpperSlope

#print axioms A211384ABC.UpperSlope.tangent_carry
