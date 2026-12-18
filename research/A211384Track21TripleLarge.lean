import A211384Track21TripleProduct
import A211384Track21TripleOrigin

/-!
# Upper bounds from a single additional prime divisor of the base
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


theorem First.transfer_control (h : First p q z) (hz : 3≤z) (ht : 1<t)
    (he : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hc : a (p*z)*pitch q z ≤ a (q*z)) :
    mult p t ≤ mult p (q*z) := by
  have hn := Nat.mul_le_mul h.hq.two_le h.hz
  have hm := Nat.pos_of_mul_pos_right (by omega : 0< m*t)
  have h₀ := mono_product h.prior h.hp.pos ht hm ho
    (by rw [mul_assoc,mul_assoc,he];exact Nat.mul_lt_mul_of_pos_left (by omega) h.hp.pos)
  rw [he] at h₀
  refine h₀.trans ?_
  have h₁ := Nat.mul_le_mul_left (mult p z) (greedy _ (by omega : 3≤q*z))
  rw [←pitch_eq h.hq.one_lt hz,mul_comm (pitch ..),←mul_assoc,←mult_eq] at h₁
  have h₂ := (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h.hd)).trans (h₁.trans hc)
  have h₃ := increasing (Nat.mul_lt_mul_of_pos_left (show q*z-1<q*z by omega) h.hp.pos)
  rw [mult_eq p (q*z-1),mult_eq p (q*z)] at h₃
  by_contra! hh
  have h₄ := (Nat.mul_le_mul_right (a (q*z-1)) hh).trans_lt h₃
  rw [Nat.mul_sub] at h₂
  simp only [Nat.succ_mul] at h₂ h₄
  omega

theorem pitch_single (hq : q.Prime) (hr : r.Prime) (hz : 3≤r*x)
    (hs : ∀ s ∈ (r*x).primeFactors, s≠q → s=r) :
    pitch q (r*x) ∣ mult q x := by
  apply Nat.dvd_of_mul_dvd_mul_right (pos _ (by omega : 0<r*x))
  rw [pitch_eq hq.one_lt hz]
  apply A211384Drop.from_cofactors (Nat.mul_pos hq.pos (by omega : 0<r*x))
  intro s h
  by_cases hh : s=q
  · rw [hh,Nat.mul_div_cancel_left _ hq.pos]
    exact dvd_mul_left ..
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  have hv := (hp.dvd_mul.mp hd).resolve_left
    (fun h₀ => hh ((Nat.prime_dvd_prime_iff_eq hp hq).mp h₀))
  rw [hs s (Nat.mem_primeFactors.mpr ⟨hp,hv,by omega⟩) hh,mul_left_comm,
    Nat.mul_div_cancel_left _ hr.pos,mult_eq q x]
  exact Nat.mul_dvd_mul_left _ (term_dvd (dvd_mul_left ..))

theorem First.transfer_single (h : First p q (r*x)) (hr : r.Prime) (hz : 3≤r*x) (ht : 1<t)
    (he : m*t=q*(r*x)-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hs : ∀ s ∈ (r*x).primeFactors, s≠q → s=r)
    (hc : a (p*(r*x))*a (q*x) ≤ a (q*(r*x))*a x) :
    mult p t ≤ mult p (q*(r*x)) := by
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  apply h.transfer_control hz ht he ho
  have hd := Nat.le_of_dvd (h.hq.pos.trans_le (mult_lower hx q))
    (pitch_single h.hq hr hz hs)
  rw [mult_eq q x,←mul_assoc] at hc
  exact (Nat.mul_le_mul_left _ hd).trans (Nat.le_of_mul_le_mul_right hc (pos _ hx))

end A211384Track20
#print axioms A211384Track20.First.transfer_control
#print axioms A211384Track20.pitch_single
#print axioms A211384Track20.First.transfer_single
