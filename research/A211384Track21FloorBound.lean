import A211384Track21Floor

/-!
# A bound on the first crossing of the final value from the divisors of the base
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


theorem TopBase.after (h : TopBase p q z)
    (ht : z<t) (hb : m*t=q*z) (ho : ¬2∣p ∨ ¬2∣m) :
    mult p t≤ mult p (q*z) := by
  have hz := h.hz
  have hp := h.hp.pos
  have hm : 0< m := Nat.pos_of_mul_pos_right
    (by rw [hb];exact Nat.mul_pos h.hq.pos (by omega) : 0< m*t)
  by_cases he : m=1
  · rw [he,one_mul] at hb
    exact le_of_eq (congrArg (mult p) hb)
  obtain ⟨r,hr,u,hu⟩ := Nat.exists_prime_and_dvd he
  have hu₀ := Nat.pos_of_mul_pos_left (by omega : 0<r*u)
  have hu₁ := Nat.le_mul_of_pos_left t hu₀
  have h₀ : r*(u*t)=q*z := by rwa [←mul_assoc,←hu]
  have h₁ : p*u*t<p*q*z := by
    rw [mul_assoc,mul_assoc,←h₀]
    exact Nat.mul_lt_mul_of_pos_left (by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt (Nat.mul_pos hu₀ (show 0<t by omega))) hp
  have h₂ := mono_product h.prior hp (hz.trans ht) hu₀
    (ho.imp_right (fun h hh => h (by rw [hu];exact dvd_mul_of_dvd_right hh _))) h₁
  apply h₂.trans
  by_contra! hd
  have heq : p*r*(u*t)=p*q*z := by rw [mul_assoc,mul_assoc,h₀]
  have h₃ : p≠2 ∨ r≠2 := by
    by_contra! hh
    have hh₁ : 2∣p := by omega
    apply ho.resolve_left (fun hn => hn hh₁)
    rw [hu,hh.2]
    exact dvd_mul_right ..
  have h₄ : First p r (u*t) := ⟨h.hp,hr,h₃,(hz.trans ht).trans_le hu₁,
    by rw [h₀];exact hd,by rw [heq];exact h.prior⟩
  exact (ht.trans_le hu₁).not_ge (h.maximal h₄ heq)

theorem FloorAt.divisor (h : FloorAt p q z d) (he : z=r*t)
    (_hr : 1<r) (hrq : r<q) (ho : ¬2∣p ∨ ¬2∣r) : d≤q*t := by
  have hz := h.source.hz
  have ht := Nat.pos_of_mul_pos_left (by omega : 0<r*t)
  have h₁ : z<q*t := by rw [he];exact Nat.mul_lt_mul_of_pos_right hrq ht
  have h₂ : r*(q*t)=q*z := by rw [mul_left_comm,←he]
  have h₃ := h.source.after h₁ h₂ ho
  exact le_of_not_gt fun hh => (h.before _ h₁.le hh).not_ge h₃

theorem TopBase.early (h : TopBase p q z) (he : z=r*t)
    (hr : 1<r) (hrq : r<q) (ho : ¬2∣p ∨ ¬2∣r) :
    ∃ d, FloorAt p q z d ∧ d≤q*t ∧ d<q*z := by
  obtain ⟨d,hf⟩ := h.floor_at
  have ht := h.hz
  have hh : t<z := by
    have := Nat.pos_of_mul_pos_left (by omega : 0<r*t)
    rw [he]
    simpa using Nat.mul_lt_mul_of_pos_right hr this
  have hl := hf.divisor he hr hrq ho
  exact ⟨d,hf,hl,hl.trans_lt (Nat.mul_lt_mul_of_pos_left hh h.hq.pos)⟩

end A211384Track20
#print axioms A211384Track20.TopBase.after
#print axioms A211384Track20.FloorAt.divisor
#print axioms A211384Track20.TopBase.early
