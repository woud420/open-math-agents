import A211384Track20Split

/-!
# Restrictions at every bad prime square using a base divisible by 24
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
open A211384Reflect19.Aligned

theorem across_bound (hp : p.Prime) (hp₀ : 601≤p) (hu : Bad (p^2))
    (he : ¬Across p 24) {b : ℕ}
    (hb : ∀ m n, (m=p-1 ∧ n=p+1 ∨ m=p+1 ∧ n=p-1) →
      b*(a m*a n) ≤ a (4*m)*a (6*n) ∧ b*(a m*a n) ≤ a (2*m)*a (12*n)) :
    b < 216*scale p+1 := by
  obtain ⟨x,y,hx,hy,h,h₀,h₁,h₂,hw⟩ := split_twenty_four hp (by omega)
  have h₃ := side_product hx hy (by decide : 0<24) (mt (extract_pair h h₀ h₁ h₂) he)
  rw [h₀,(scale_eq hp (by omega) hu).2,show a 24=216 by decide] at h₃
  have h₄ := hb (p-1) (p+1) (by omega)
  have h₅ := hb (p+1) (p-1) (by omega)
  have h₆ : b*(a (p-1)*a (p+1))≤a (x*24)*a (y*24) := by
    rcases hw with ⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩ <;> rw [hu,hv]
    · exact h₄.1
    · rw [mul_comm (a (p-1)),mul_comm (a (6*(p-1)))];exact h₅.1
    · exact h₄.2
    rw [mul_comm (a (p-1)),mul_comm (a (12*(p-1)))];exact h₅.2
  have h₇ := h₆.trans h₃
  rw [mul_left_comm b,mul_assoc (a (p-1))] at h₇
  have h₈ := Nat.le_of_mul_le_mul_left h₇ (pos _ (by omega : 0<p-1))
  have h₉ := increasing (by omega : p<p+1)
  have h₁₀ := increasing (show 24<p by omega)
  rw [show a 24=216 by decide] at h₁₀
  by_contra! hh
  have h₁₁ := Nat.mul_le_mul hh h₉.le
  rw [add_mul,one_mul,mul_assoc,mul_comm (scale p)] at h₁₁
  rw [add_mul,one_mul,mul_comm (a p*scale p)] at h₈
  exact (by omega : ¬(216*(a p*scale p)+a p≤216*(a p*scale p)+216)) (h₁₁.trans h₈)

theorem across_four (hp : p.Prime) (hu : Bad (p^2))
    (hh : scale p≤4) : Across p 24 := by
  have hp₀ : 601≤p := by
    by_contra! h
    exact bounded _ ((Nat.pow_le_pow_left (show p≤600 by omega) 2).trans (by decide)) hu
  by_contra he
  have hb := across_bound (b:=1050) hp hp₀ hu he (by
    intro m n h
    have hm : 600≤ m := by omega
    have hn : 600≤n := by omega
    have hl : m≤n+2 := by omega
    have hr : n≤ m+2 := by omega
    refine ⟨?_,two_twelve hm hn hl hr⟩
    rw [show 1050*(a m*a n)=30*a m*(35*a n) by ring]
    have h₁ := over36 A211384AP19.six hn
    exact Nat.mul_le_mul (thirty (by omega)) (by omega))
  omega

end A211384Track20
#print axioms A211384Track20.across_bound
#print axioms A211384Track20.across_four
