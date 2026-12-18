import A211384Track21CrossPrice

/-!
# A power bound at the first odd crossing, without an upper bound on the base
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

theorem TopBase.cross_semi (h : TopBase 2 q z) (hc : CrossLast 2 q z 1 d)
    (hd : 4*z≤d) (hu : u.Prime) (hv : v.Prime) (hs : u≤v) (he : d=u*v) :
    u=2 := by
  have h₁ : M d≤a u*a v := by
    rw [he]
    exact Nat.le_of_dvd (Nat.mul_pos (pos _ hu.pos) (pos _ hv.pos))
      ((semi_upper hu hv).trans (Nat.lcm_dvd_mul ..))
  by_contra h₂
  have h₃ : v≤z := by have := h.small hc hu (.inr h₂) he;omega
  have h₄ : u*v≤2*q*z := by have := hc.right;rw [mul_assoc];omega
  have h₅ : a 32≤2^36 := by decide +kernel
  by_cases hh : u≤32
  · exact (h.cross_price hc hd hd).not_ge (h₁.trans
      (Nat.mul_le_mul ((increasing.monotone hh).trans h₅) (increasing.monotone h₃)))
  have h₆ := quarter_product h.prior (by omega : 32≤u) (by omega : 32≤v) h₄
  have h₇ := (increasing.monotone (show 16≤32 by decide)).trans h₅
  exact (h.cross_price hc hd (by omega : 4*(u*v/4)≤d)).not_ge
    (h₁.trans (h₆.trans (Nat.mul_le_mul_right _ h₇)))

theorem TopBase.cross_odd (h : TopBase 2 q z) (hc : CrossLast 2 q z 1 d)
    (ho : ¬2∣d) : d^2≤z^3 := by
  have hz := h.binary_floor
  rcases lt_or_ge d (4*z) with hd|hd
  · exact (Nat.pow_le_pow_left hd.le 2).trans (by
      rw [mul_pow,pow_succ z 2,mul_comm (z^2)]
      exact Nat.mul_le_mul_right _ (by omega))
  have h₀ := (hc.large_jump (by omega)).2.2
  let r := d.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t,ht⟩ := Nat.minFac_dvd d
  change d=r*t at ht
  have hr' : r≠2 := by intro he;rw [ht,he] at ho;exact ho (dvd_mul_right ..)
  have ht' : t≤z := by have := h.small hc hr (.inr hr') ht;omega
  have hr₀ : r≤t := Nat.le_of_mul_le_mul_left
    (by rw [←ht,←sq];exact Nat.minFac_sq_le_self (by omega) h₀) hr.pos
  have hp : ¬t.Prime := fun hp => hr' (h.cross_semi hc hd hr hp hr₀ ht)
  have ht₁ := hr.one_lt.trans_le hr₀
  have h₁ : r≤t.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : t≠1)).one_lt
    ((Nat.minFac_dvd t).trans (by rw [ht];exact dvd_mul_left ..))
  have h₂ := (Nat.pow_le_pow_left h₁ 2).trans (Nat.minFac_sq_le_self (by omega) hp)
  rw [ht,mul_pow,pow_succ z 2,mul_comm (z^2)]
  exact Nat.mul_le_mul (h₂.trans ht') (Nat.pow_le_pow_left ht' 2)

end A211384Track20
#print axioms A211384Track20.TopBase.cross_semi
#print axioms A211384Track20.TopBase.cross_odd
