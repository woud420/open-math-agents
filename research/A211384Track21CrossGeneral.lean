import A211384Track21CrossOdd
import A211384Track20LargerAll

/-!
# A power bound at first crossings with arbitrary prime scale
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

theorem CrossLast.scale_price (hc : CrossLast p q z 1 d) (hz : z≤x) (hd : p*x≤d) :
    a x<M d := by
  have hz' := hc.source.hz
  have hp := hc.source.hp.one_lt
  have hx : x<p*x := by simpa using Nat.mul_lt_mul_of_pos_right hp (show 0<x by omega)
  have h₁ := Nat.mul_le_mul_right (a x) (hc.bound x (by omega) (by omega))
  rw [←mult_eq] at h₁
  have h₂ := hc.cost.trans (Nat.mul_le_mul_left _ (greedy d hc.size))
  exact Nat.lt_of_mul_lt_mul_left ((h₁.trans (increasing.monotone hd)).trans_lt
    (by omega : a d< mult p z*M d))

theorem scale_product (he : ¬Decrease N) (hk : 0<k) (hu : 8*k≤u) (hv : 8*k≤v) (hn : u*v<N) :
    ∃ x : ℕ, k*x≤u*v ∧ a u*a v ≤ a (4*k)*a x := by
  obtain ⟨i,hi,hi',ha,hb⟩ := odd_round (by omega : 0<4*k) u
  obtain ⟨j,hj,_,hc,hd⟩ := odd_round (by omega : 0<4*k) v
  have ho := Nat.mul_le_mul (show i*(4*k)≤2*u by omega) (show j*(4*k)≤2*v by omega)
  have hl : k*(i*j*(4*k))≤u*v := by
    rw [show i*(4*k)*(j*(4*k))=4*(k*(i*j*(4*k))) by ring,show 2*u*(2*v)=4*(u*v) by ring] at ho
    exact Nat.le_of_mul_le_mul_left ho (by decide)
  refine ⟨i*j*(4*k),hl,?_⟩
  rw [mul_comm (a (4*k))]
  exact (Nat.mul_le_mul (increasing.monotone ha) (increasing.monotone hc)).trans
    (A211384GrowthTriple.super he hi hj (by omega : 1<4*k) (.inl hi')
      ((Nat.le_mul_of_pos_left _ hk).trans_lt (hl.trans_lt hn)))

theorem CrossLast.scale_weight (hc : CrossLast p q z 1 d)
    (hz : 120000≤z) (hd : 2*p*z≤d) (hx : 2*p*x≤d) :
    2^122*a x<M d := by
  let y := max x z
  have hp := hc.source.hp.two_le
  have hl : z≤2*y := by unfold y;omega
  have hm : 2*p*y≤d := by
    rcases le_total x z with h|h
    · unfold y
      rw [max_eq_right h]
      exact hd
    unfold y
    rwa [max_eq_left h]
  have hn := hc.right
  have hu : 2*y< p*q*z := by
    rw [mul_assoc]
    have h₁ := Nat.mul_le_mul_right (q*z) hp
    have h₂ := Nat.mul_le_mul_right y (show 2≤2*p by omega)
    omega
  have h₀ := high_binary hc.source.prior (show 120000≤y by unfold y;omega) hu
  have h₁ := Nat.mul_le_mul h₀ (increasing.monotone (show x≤y by unfold y;omega))
  rw [←mult_eq] at h₁
  exact h₁.trans_lt (hc.scale_price hl (by rw [←mul_assoc,mul_comm p 2];exact hm))

theorem CrossLast.scale_semi (hc : CrossLast p q z 1 d)
    (hz : 120000≤z) (hs : a (16*p)≤2^122) (hd : 2*p*z≤d)
    (h₀ : 2*p≤u) (hu : u.Prime) (hv : v.Prime) (hl : u≤v) (he : d=u*v) :
    False := by
  have h₁ : M d≤a u*a v := by
    rw [he]
    exact Nat.le_of_dvd (Nat.mul_pos (pos _ hu.pos) (pos _ hv.pos))
      ((semi_upper hu hv).trans (Nat.lcm_dvd_mul ..))
  have hp := hc.source.hp.one_lt
  have h₄ : u*v<p*q*z := by
    rw [mul_assoc,←he]
    have hm := Nat.mul_pos hc.source.hq.pos (show 0<z by omega)
    exact hc.right.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right hp hm)
  by_cases hh : u≤16*p
  · have hx : 2*p*v≤d := by rw [he];exact Nat.mul_le_mul_right _ h₀
    exact (hc.scale_weight hz hd hx).not_ge (h₁.trans
      (Nat.mul_le_mul_right _ ((increasing.monotone hh).trans hs)))
  obtain ⟨x,hx,h₆⟩ := scale_product hc.source.prior (by omega : 0<2*p)
    (by omega : 8*(2*p)≤u) (by omega) h₄
  have h₇ := (increasing.monotone (show 4*(2*p)≤16*p by omega)).trans hs
  rw [←he] at hx
  exact (hc.scale_weight hz hd hx).not_ge (h₁.trans
    (h₆.trans (Nat.mul_le_mul_right _ h₇)))

theorem TopBase.cross_general (h : TopBase p q z) (hc : CrossLast p q z 1 d)
    (hp : p≠2) (hz : 120000≤z) (hs : a (16*p)≤2^122) (hk : (2*p)^2≤z) :
    d^2≤z^3 := by
  have hd' := hc.size
  rcases lt_or_ge d (2*p*z) with hd|hd
  · exact (Nat.pow_le_pow_left hd.le 2).trans (by
      rw [mul_pow,pow_succ z 2,mul_comm (z^2)]
      exact Nat.mul_le_mul_right _ hk)
  have h₀ := (hc.large_jump ((Nat.mul_le_mul_right z
    (show p≤2*p by omega)).trans hd)).2.2
  let r := d.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t,ht⟩ := Nat.minFac_dvd d
  change d=r*t at ht
  have ht' : t≤z := by have := h.small hc hr (.inl hp) ht;omega
  have hr₀ : r≤t := Nat.le_of_mul_le_mul_left
    (by rw [←ht,←sq];exact Nat.minFac_sq_le_self (by omega) h₀) hr.pos
  have hp' : ¬t.Prime := fun htp => hc.scale_semi hz hs hd (by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0<z)
      exact hd.trans (by rw [ht];exact Nat.mul_le_mul_left _ ht')) hr htp hr₀ ht
  have ht₁ := hr.one_lt.trans_le hr₀
  have h₁ : r≤t.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : t≠1)).one_lt
    ((Nat.minFac_dvd t).trans (by rw [ht];exact dvd_mul_left ..))
  have h₂ := (Nat.pow_le_pow_left h₁ 2).trans (Nat.minFac_sq_le_self (by omega) hp')
  rw [ht,mul_pow,pow_succ z 2,mul_comm (z^2)]
  exact Nat.mul_le_mul (h₂.trans ht') (Nat.pow_le_pow_left ht' 2)

end A211384Track20
#print axioms A211384Track20.CrossLast.scale_price
#print axioms A211384Track20.scale_product
#print axioms A211384Track20.CrossLast.scale_weight
#print axioms A211384Track20.CrossLast.scale_semi
#print axioms A211384Track20.TopBase.cross_general
