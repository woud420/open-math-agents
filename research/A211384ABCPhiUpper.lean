import A211384ABCPhiHalf

/-!
# An upper half obstruction to the maximal jump

For q=(p+1)/2, a(p+1) divides 8DX, so the auxiliary modulus at
the upper half index must be large. When q is prime it is only 3.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000


theorem adjacent_dvd :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^3)=a (p^3-1)+1 →
      mass (a (p^3)*a (p^3-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a (p^3) →
      a (p^2)=a (p^2-1)+a p →
      let D := a (p^2+p+1)-a (p^2+p)
      D^1000≤a p → a (p+1)∣8*D*a p ∧ 3∣D := by
  filter_upwards [full_jump,small_phi,eventually_ge_atTop 5] with p h f hp₅ hp hu hm hw D hd
  obtain ⟨_,hS,ha,_⟩ := h hp hu hm hw
  have hX := pos _ hp.pos
  have hY := pos (p-1) (by omega)
  have hx := OMA.A211384.prime_increment _ (by omega) hp
  have h₁ := term_dvd (show p+1∣p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  have h₂ := term_dvd (show p+1∣p^2+p by rw [sq,←Nat.mul_succ];exact dvd_mul_left ..)
  obtain ⟨b,Z,_,hz,h₃⟩ := f hp hu hm hd
  rw [hz] at h₂
  rw [hS] at h₁
  have h₄ : a (p+1)∣8*D*a p := by
    refine joint (b:=b) hX hY h₁ h₂ ?_
    rcases h₃ with ⟨h₃,_,h₅⟩|⟨_,_,h₅,_⟩
    · rw [hz,ha] at h₅
      exact .inl ⟨h₃,h₅⟩
    exact .inr h₅
  have h₅ := hp.odd_of_ne_two (by omega)
  have h₆ : 3∣a (p-1) := (show 3∣a 2 by decide).trans (term_dvd
    (show 2∣p-1 by obtain ⟨k,hk⟩ := h₅;omega))
  have h₇ : 3∣a (p+1) := (show 3∣a 2 by decide).trans (term_dvd
    (show 2∣p+1 by obtain ⟨k,hk⟩ := h₅;omega))
  have h₈ := (Nat.prime_three.dvd_mul.mp (h₇.trans h₄)).resolve_right (by omega)
  exact ⟨h₄,by omega⟩

theorem upper_obstruction :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^3)=a (p^3-1)+1 →
      mass (a (p^3)*a (p^3-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a (p^3) →
      a (p^2)=a (p^2-1)+a p →
      let D := a (p^2+p+1)-a (p^2+p)
      D^1000≤a p → ∀ q, p+1=2*q →
      a p≤1024*D^3*(gapModulus q)^2 ∧ ¬q.Prime := by
  filter_upwards [adjacent_dvd,eventually_ge_atTop 5] with p h hp₅ hp hu hm hw D hd q he
  have hq : 3≤q := by omega
  obtain ⟨h₀,h₁⟩ := h hp hu hm hw hd
  have hD : 0<D := Nat.sub_pos_of_lt (increasing (Nat.lt_succ_self _))
  change 3∣D at h₁
  change a (p+1)∣8*D*a p at h₀
  have h₂ : 0<gapModulus q := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro r hr
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hr
    have := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hpr.pos
    exact (pos _ (show 0<gapDivisor q r by unfold gapDivisor; split <;> omega)).ne'
  have h₃ := half_bound hp hq he (by positivity) h₀ h₂
    (fun _ hr => Finset.dvd_lcm (f:=fun r => a (gapDivisor q r)) hr)
  rw [mul_pow,←mul_assoc,show 2*8^3=1024 by decide] at h₃
  refine ⟨h₃,fun h₄ => ?_⟩
  have h₅ : gapModulus q=3 := by
    rw [gapModulus,h₄.primeFactors,Finset.lcm_singleton]
    simp only [gapDivisor,ite_eq_right (by omega : q≠2),Nat.div_self h₄.pos,mul_one]
    decide
  rw [h₅] at h₃
  have h₆ : 10000≤D^997 := calc
    _ ≤ 3^9 := by decide
    _ ≤ D^9 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right hD (by decide)
  have h₇ := Nat.mul_le_mul_left (D^3) h₆
  rw [←pow_add,show 3+997=1000 by decide] at h₇
  have : 0<D^3 := by positivity
  norm_num at h₃
  omega

#print axioms upper_obstruction
end A211384Bridge.Phi
