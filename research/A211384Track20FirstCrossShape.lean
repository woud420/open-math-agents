import A211384Track20FirstCrossSquare

/-!
# The only possible binary crossing beyond the square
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

theorem CrossLast.no_high_two (hc : CrossLast 2 q z 1 d)
    (hd : 2*z≤d) (i : ℕ) (he : d=2^(i+1)) : False := by
  have h₀ : z≤2^i := by rw [he,pow_succ'] at hd;omega
  have h₁ : 2^i<d := by
    rw [he,pow_succ']
    have : 0<(2:ℕ)^i := by positivity
    omega
  have h₂ := hc.bound _ (by simpa using h₀) h₁
  have h₃ := Nat.mul_le_mul_right (a (2^i)) h₂
  rw [←mult_eq,←pow_succ',←he] at h₃
  have h₄ := A211384Prong.power_modulus Nat.prime_two i
  rw [←he] at h₄
  have := hc.cost.trans ((Nat.mul_le_mul_left _ ((greedy d hc.size).trans h₄)).trans h₃)
  omega

theorem TopBase.binary_shape (h : TopBase 2 q z) (hc : CrossLast 2 q z 1 d)
    (hd : z^2≤d) :
    ∃ i r : ℕ, r.Prime ∧ r≠2 ∧ d=2^(i+1)*r ∧ 2^(i+1)≤z ∧
      (2^(i+1)=z → r=q) := by
  have hz := h.hz
  have hd₀ := hc.size
  have hd₁ : 2*z≤d := (Nat.mul_le_mul_right z hz).trans (by rw [←sq];exact hd)
  have hnp := (hc.large_jump hd₁).2.2
  obtain ⟨l,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd (show d≠0 by omega)
  cases l with
  | zero =>
    simp only [pow_zero,one_mul] at he
    have h₂ : ¬2∣d := by rw [he];obtain ⟨a,ha⟩ := hu;omega
    exact (hd.not_gt (h.lower_factor hc (.inr h₂) hnp h.hq.two_le)).elim
  | succ i =>
    let b := 2^(i+1)
    change d=b*u at he
    have hb : 2≤b := by
      unfold b
      rw [pow_succ']
      have : 0<(2:ℕ)^i := by positivity
      omega
    have hu₁ : u≠1 := by
      intro hh
      rw [hh,mul_one] at he
      exact hc.no_high_two hd₁ i he
    let r := u.minFac
    have hr : r.Prime := Nat.minFac_prime hu₁
    obtain ⟨t,ht⟩ := Nat.minFac_dvd u
    change u=r*t at ht
    have hr₂ : r≠2 := by
      obtain ⟨y,hy⟩ := hu
      intro h₀
      rw [h₀] at ht
      omega
    have hu₀ : 0<u := by obtain ⟨y,hy⟩ := hu;omega
    have h₀ : d=r*(b*t) := by rw [he,ht,mul_left_comm]
    have h₁ := h.small hc hr (.inr hr₂) h₀
    have h₂ : b*t≤z := by omega
    have hu₂ : u.Prime := by
      by_contra hnp'
      have h₃ : r≤t := Nat.le_of_mul_le_mul_left
        (by rw [←ht,←sq];exact Nat.minFac_sq_le_self hu₀ hnp') hr.pos
      have h₄ : r<b*t := by nlinarith [hr.two_le]
      have h₅ := Nat.mul_lt_mul_of_lt_of_le (h₄.trans_le h₂) h₂ (by have := hr.two_le;omega)
      rw [←h₀,←sq] at h₅
      omega
    have h₃ : u=r := by simpa [r] using hu₂.minFac_eq.symm
    have h₄ : d=r*b := by rw [he,h₃,mul_comm]
    have h₅ := h.small hc hr (.inr hr₂) h₄
    exact ⟨i,r,hr,hr₂,by rw [he,h₃],by change b≤z;omega,by change b=z → r=q;omega⟩

end A211384Track20
#print axioms A211384Track20.CrossLast.no_high_two
#print axioms A211384Track20.TopBase.binary_shape
