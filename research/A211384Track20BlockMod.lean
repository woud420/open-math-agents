import A211384Track20Block

/-!
# The odd remainder forces large divisors of the exponent quotient
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {j e L : ℕ}

theorem lift_plus (hr : 0<r) (hj : j%2=1) (hg : 2*v∣e) (hv : v∣j) :
    r^v+1∣r^j+1 ∧ r^v+1∣r^e-1 := by
  obtain ⟨t,ht⟩ := hv
  have ht₀ : t%2=1 := by
    have h : ¬2∣t := fun hh => by have := hh.trans (show t∣j by rw [ht];exact dvd_mul_left ..);omega
    omega
  have h₀ : r^v+1∣r^(2*v)-1 := by
    rw [mul_comm,pow_mul,show (r^v)^2-1=(r^v+1)*(r^v-1) by
      simpa using Nat.pow_two_sub_pow_two (r^v) 1]
    exact dvd_mul_right ..
  refine ⟨?_,h₀.trans (Nat.pow_sub_one_dvd_pow_sub_one r hg)⟩
  obtain ⟨b,hb⟩ := (show 2∣t-1 by omega)
  have h₁ : j=(2*v)*b+v := by
    conv_lhs => rw [ht,show t=2*b+1 by omega]
    ring
  have h₂ := h₀.trans (Nat.pow_sub_one_dvd_pow_sub_one r (dvd_mul_right _ b))
  have h₃ := (Nat.modEq_iff_dvd' (show 1≤r^(2*v*b) from Nat.pow_pos hr)).mpr h₂
  have h₄ := (h₃.mul_right (r^v)).add_right 1
  rw [one_mul,←pow_add,←h₁] at h₄
  exact (h₄.dvd_iff dvd_rfl).mp dvd_rfl

theorem quotient_test (hr : r.Prime) (hj : j%2=1)
    (hs : L∣∑ b ∈ range t, (r^e)^b) (hm : L*B=r^j+1) :
    ∀ v, 2*v∣e → v∣j → r^v+1∣B*t := by
  intro v hv hv'
  obtain ⟨h₀,h₁⟩ := lift_plus hr.pos hj hv hv'
  rw [←hm,mul_comm] at h₀
  have h₂ := Nat.dvd_gcd h₀ (h₁.trans (dvd_mul_left _ B))
  rw [Nat.gcd_mul_left] at h₂
  exact h₂.trans (Nat.mul_dvd_mul_left _ (geometric_mod hr hs))

end A211384Track20
#print axioms A211384Track20.lift_plus
#print axioms A211384Track20.quotient_test
