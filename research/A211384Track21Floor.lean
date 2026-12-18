import A211384Track21CrossShared
import A211384Track21CrossSmall

/-!
# The first index at or below the final quotient
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


/-- This moving threshold also covers an earlier fall followed by recovery. -/
structure FloorAt (p q z d : ℕ) : Prop where
  source : TopBase p q z
  lower : z<d
  upper : d≤q*z
  below : mult p d≤ mult p (q*z)
  before : ∀ x, z≤x → x<d → mult p (q*z)< mult p x

theorem TopBase.floor_at (h : TopBase p q z) : ∃ d, FloorAt p q z d := by
  classical
  have ht : z<q*z := by simpa using Nat.mul_lt_mul_of_pos_right h.hq.one_lt (show 0<z by have := h.hz;omega)
  have ex : ∃ d, z<d ∧ mult p d≤ mult p (q*z) := ⟨_,ht,le_rfl⟩
  obtain ⟨ha,hb⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,h,ha,Nat.find_min' ex ⟨ht,le_rfl⟩,hb,?_⟩
  intro x hx hl
  rcases hx.eq_or_lt with hh|hh
  · rw [←hh];exact h.hd
  exact lt_of_not_ge fun hs => Nat.find_min ex hl ⟨hh,hs⟩

theorem FloorAt.price (h : FloorAt p q z d) (hx : z≤x) (hl : p*x≤d) :
    a x<a d-a (d-1) := by
  have hh := h.source.hz
  have ht := h.lower
  have h₀ := h.before (d-1) (by omega) (by omega)
  have h₁ := Nat.mul_le_mul_right (a (d-1)) h₀
  rw [Nat.succ_mul,←mult_eq] at h₁
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_left (show d-1<d by omega) h.source.hp.pos)
  have h₃ := Nat.mul_le_mul_right (a d) h.below
  rw [←mult_eq] at h₃
  have h₄ := h.before x hx ((by simpa using Nat.mul_lt_mul_of_pos_right h.source.hp.one_lt (show 0<x by omega) : x<p*x).trans_le hl)
  have h₅ := Nat.mul_le_mul_right (a x) h₄
  rw [Nat.succ_mul,←mult_eq] at h₅
  have h₆ := increasing.monotone hl
  have h₇ : (mult p (q*z)+1)*(a x+a (d-1))< (mult p (q*z)+1)*a d := by
    rw [mul_add,add_mul,add_mul,add_mul,one_mul,one_mul,one_mul]
    omega
  have := Nat.lt_of_mul_lt_mul_left h₇
  omega

theorem FloorAt.small (h : FloorAt p q z d) (hr : r.Prime)
    (ho : p≠2 ∨ r≠2) (he : d=r*t) :
    t<z ∨ (t=z ∧ r=q) := by
  have hz := h.source.hz
  have hd := h.lower
  have ht : 0<t := Nat.pos_of_mul_pos_left (by omega : 0<r*t)
  have ht' : t<d := by rw [he];simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt ht
  have hh := h.upper
  rcases hh.eq_or_lt with hu|hu
  · rcases lt_or_ge t z with hs|hs
    · exact .inl hs
    have h₁ := h.before _ hs ht'
    have h₂ : p*r*t=p*q*z := by rw [mul_assoc,mul_assoc,←he,hu]
    have h₃ : First p r t := ⟨h.source.hp,hr,ho,hz.trans_le hs,
      by rw [←he,hu];exact h₁,by rw [h₂];exact h.source.prior⟩
    have h₄ := le_antisymm (h.source.maximal h₃ h₂) hs
    subst t
    exact .inr ⟨rfl,Nat.eq_of_mul_eq_mul_right ht (he.symm.trans hu)⟩
  left
  by_contra! hs
  have h₁ := h.before _ hs ht'
  have h₂ : ¬2∣p ∨ ¬2∣r := by have := h.source.hp.eq_two_or_odd;have := hr.eq_two_or_odd;omega
  have h₃ := mono_product h.source.prior h.source.hp.pos (hz.trans_le hs) hr.pos h₂
    (by rw [mul_assoc,mul_assoc,←he];exact Nat.mul_lt_mul_of_pos_left hu h.source.hp.pos)
  rw [←he] at h₃
  exact h₁.not_ge (h₃.trans h.below)

end A211384Track20
#print axioms A211384Track20.TopBase.floor_at
#print axioms A211384Track20.FloorAt.price
#print axioms A211384Track20.FloorAt.small
