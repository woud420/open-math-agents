import A211384Track20FirstCrossBinary

/-!
# Maximizing the base with the first prime fixed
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

structure TopBase (p q z : ℕ) : Prop extends First p q z where
  maximal : ∀ {r t : ℕ}, First p r t → p*r*t=p*q*z → t≤z

theorem First.top_base (h : First p q z) :
    ∃ r t, TopBase p r t ∧ p*r*t=p*q*z ∧ z≤t ∧ r≤q := by
  classical
  let D := fun r => ∃ t, First p r t ∧ p*r*t=p*q*z
  have ex : ∃ r, D r := ⟨q,z,h,rfl⟩
  obtain ⟨t,ht,he⟩ := Nat.find_spec ex
  have hx := Nat.find_min' ex (show D q from ⟨z,h,rfl⟩)
  have hw : ∀ {r u}, First p r u → p*r*u=p*Nat.find ex*t → u≤t := by
    intro r u hh hu
    have hy := Nat.find_min' ex (show D r from ⟨u,hh,hu.trans he⟩)
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos h.hp.pos ht.hq.pos)
    exact (Nat.mul_le_mul_right u (Nat.mul_le_mul_left _ hy)).trans_eq hu
  exact ⟨Nat.find ex,t,⟨ht,hw⟩,he,hw h he.symm,hx⟩

theorem TopBase.drop (h : TopBase p q z)
    (hr : r.Prime) (ho : p≠2 ∨ r≠2) (ht : z<t) (hl : r*t≤q*z)
    (hs : mult p (r*t)< mult p z) : mult p t< mult p z := by
  rcases lt_or_eq_of_le hl with hh|hh
  · have h₁ : p*r*t<p*q*z := by rw [mul_assoc,mul_assoc];exact Nat.mul_lt_mul_of_pos_left hh h.hp.pos
    have h₂ : ¬2∣p ∨ ¬2∣r := by have := hr.eq_two_or_odd;have := h.hp.eq_two_or_odd;omega
    exact (mono_product h.prior h.hp.pos (h.hz.trans ht) hr.pos h₂ h₁).trans_lt hs
  by_contra! hb
  have hi : p*r*t=p*q*z := by rw [mul_assoc,mul_assoc,hh]
  have hf : First p r t := ⟨h.hp,hr,ho,h.hz.trans ht,hs.trans_le hb,by rw [hi];exact h.prior⟩
  exact ht.not_ge (h.maximal hf hi)

theorem TopBase.small (h : TopBase p q z) (hc : CrossLast p q z 1 d)
    (hr : r.Prime) (ho : p≠2 ∨ r≠2) (he : d=r*t) :
    t<z ∨ (t=z ∧ r=q) := by
  have hx := hc.index
  rw [one_mul] at hx
  have hy : t<d := by
    have ht : 0<t := by have := hc.size;by_contra! hh;rw [show t=0 by omega,mul_zero] at he;omega
    rw [he];simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt ht
  rcases lt_trichotomy t z with ht|ht|ht
  · exact .inl ht
  · subst t
    refine .inr ⟨rfl,?_⟩
    have hz := h.hz
    have h₀ := hc.right
    rw [he] at h₀
    rcases lt_or_eq_of_le h₀ with h₁|h₁
    · have hl := Nat.lt_of_mul_lt_mul_right h₁
      have ho' : ¬2∣p ∨ ¬2∣r := by have := hr.eq_two_or_odd;have := h.hp.eq_two_or_odd;omega
      have h₂ := mono_product h.prior h.hp.pos hz hr.pos ho' (by
        rw [mul_assoc,mul_assoc];exact Nat.mul_lt_mul_of_pos_left h₁ h.hp.pos)
      rw [←he] at h₂
      exact (hc.low.not_ge h₂).elim
    exact Nat.eq_of_mul_eq_mul_right (by omega) h₁
  have h₀ := h.drop hr ho ht (he ▸ hc.right) (he ▸ hc.low)
  exact (h₀.not_ge (hc.bound _ (by omega) hy)).elim

end A211384Track20
#print axioms A211384Track20.First.top_base
#print axioms A211384Track20.TopBase.drop
#print axioms A211384Track20.TopBase.small
