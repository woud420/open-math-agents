import A211384Track22FiniteJointLossOrbitFullLeast
import A211384Track22FiniteSpanRiseAll

/-!
# A quotient product for a small second prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_mild_lower (hl : z.primeFactors.card=6) (hm : a z=modulus z) :
    a z*a (Nat.sqrt z)≤∏ i∈z.primeFactors,a (z/i) := by
  let f := z.primeFactors.orderEmbOfFin hl
  have hf : ∀ i : Fin 6, Factor z (f i) :=
    fun i=>joint_orbit_factor (z.primeFactors.orderEmbOfFin_mem hl i)
  have hg : ∀ i : Fin 6, f i∈z.primeFactors := fun i=>z.primeFactors.orderEmbOfFin_mem hl i
  have h₁ := f.strictMono (show (0:Fin 6)<1 by decide)
  have h₂ := f.strictMono (show (1:Fin 6)<2 by decide)
  have h₃ := f.strictMono (show (2:Fin 6)<3 by decide)
  have h₄ := f.strictMono (show (3:Fin 6)<4 by decide)
  obtain ⟨x,hx⟩ := (hf 0).corner_five (hf 1) (hf 2) (hf 3) (hf 4) h₁ h₂ h₃ h₄
  have hz := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (hg 0)).2.2
  have h₅ := Nat.pos_of_mul_pos_left (hx ▸ hz : 0<_*x)
  let d := (f 2)*(f 3)*(f 4)*x
  have h₆ : z=(f 0*f 1)*d := by rw [hx];unfold d;ac_rfl
  have h₇ := (hf 4).prime.large
  have h₈ : f 0*f 1≤d := by
    unfold d
    exact le_trans (Nat.mul_le_mul (le_trans h₁.le h₂.le) (le_trans h₂.le h₃.le))
      (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ h₅))
  have h₉ := Nat.sqrt_le_sqrt (le_trans h₆.le (Nat.mul_le_mul_right d h₈))
  rw [Nat.sqrt_eq] at h₉
  apply le_trans _ (joint_hept_save (hg 0) (hg 1) h₁.ne ⟨d,h₆⟩ hm)
  have h₁₀ := Nat.mul_pos (Nat.zero_lt_of_lt (hf 0).prime.large)
    (Nat.zero_lt_of_lt (hf 1).prime.large)
  apply Nat.mul_le_mul_left
  apply term_mono
  rw [h₆,Nat.mul_div_cancel_left _ h₁₀]
  rwa [←h₆]

theorem joint_mild_quot (hp : IsPrime q) (hz : 1<z) (ha : a (q*z)=modulus (q*z)) :
    Q q z≤∏ r∈z.primeFactors,Q q (z/r) := by
  let b := ∏ r∈z.primeFactors,Q q (z/r)
  have h₁ : K q z∣b := by
    by_contra hu
    obtain ⟨r,y,hr,_,he,hb⟩ := factor_missing hp (by omega : 0<z) hu
    have hh : r∈z.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,⟨y,he⟩,by omega⟩
    have he' : z/r=y := by rw [he,Nat.mul_div_cancel_left _ (by have := hr.large; omega)]
    have hd := Finset.dvd_prod_of_mem (fun r=>Q q (z/r)) hh
    exact hb (dvd_trans (residual_dvd ..) (by rw [←he'];exact hd))
  have h₂ : 0<b := Finset.prod_pos fun r hr=>q_pos (by have := hp.large;omega) (joint_hept_pos hr)
  have hf := Nat.le_of_dvd h₂ h₁
  rwa [←reset_quotient ha] at hf

theorem Peak.joint_mild_rise (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 3≤q) :
    a (z-1)^2<14*Q q z := by
  have h₁ := h.span_rise_endpoint hz hs hf hh hd (k:=0)
    (by rw [Nat.pow_zero,Nat.mul_one];omega : 4*2^0≤q+1)
  have hp := slot_gcd h
  have h₂ : a (z-1)≤2*Q 2 z := by omega
  rw [Nat.pow_one, Nat.pow_zero, Nat.mul_one] at h₁
  have h₃ := Nat.mul_le_mul_right (a (z-1)) h₂
  rw [Nat.mul_assoc, ←Nat.pow_two] at h₃
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_mild_lower
#print axioms A211384Rounding.joint_mild_quot
#print axioms A211384Rounding.Peak.joint_mild_rise
