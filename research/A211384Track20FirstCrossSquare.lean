import A211384Track20FirstCrossMax

/-!
# Bounding the earliest crossing with an odd first prime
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

theorem CrossLast.large_jump (h : CrossLast p q z m d) (hi : p*z≤d) :
    a z<a d-a (d-1) ∧ a z<M d ∧ ¬d.Prime := by
  have h₀ := increasing.monotone hi
  rw [mult_eq] at h₀
  have h₁ : a d<a d+p := Nat.lt_add_of_pos_right h.source.hp.pos
  have h₂ := Nat.lt_of_mul_lt_mul_left ((h₀.trans_lt h₁).trans_le h.cost)
  refine ⟨h₂,h₂.trans_le (greedy d h.size),?_⟩
  intro hp
  have h₃ := OMA.A211384.prime_increment d h.size hp
  have h₄ := h.source.hz.trans_le (increasing.id_le z)
  omega

theorem TopBase.lower_factor (h : TopBase p q z) (hc : CrossLast p q z 1 d)
    (hp : p≠2 ∨ ¬2∣d) (hd : ¬d.Prime) (hq : p≤q) : d<z^2 := by
  have hd₀ := hc.size
  let r := d.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t,he⟩ := Nat.minFac_dvd d
  change d=r*t at he
  have hr₀ : r≤t := Nat.le_of_mul_le_mul_left
    (by rw [←he,←sq];exact Nat.minFac_sq_le_self (by omega) hd) hr.pos
  have ho : p≠2 ∨ r≠2 := by
    by_contra! h₀
    exact hp.resolve_left (by omega) (by rw [he,h₀.2];exact dvd_mul_right ..)
  have h₀ := h.small hc hr ho he
  by_cases ht : t<z
  · rw [he,sq]
    exact Nat.mul_lt_mul_of_le_of_lt (hr₀.trans ht.le) ht (by have := h.hz;omega)
  obtain ⟨ht',hr'⟩ := h₀.resolve_left ht
  subst t
  have hi : p*z≤d := by rw [he,hr'];exact Nat.mul_le_mul_right z hq
  have ha := (hc.large_jump hi).2.1
  by_cases hh : r=z
  · rw [he,←hh,←sq] at ha
    have h₁ := A211384Prong.power_modulus hr 1
    simp only [pow_one] at h₁
    exact (ha.not_ge h₁).elim
  rw [he,sq]
  exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hr₀ hh) (by have := h.hz;omega)

theorem TopBase.short_first (h : TopBase p q z) (hc : CrossLast p q z 1 d)
    (hp : p≠2 ∨ ¬2∣d) (hq : p≤q) :
    d<z^2 ∨ (d.Prime ∧ d<p*z) := by
  by_cases hd : d.Prime
  · exact .inr ⟨hd,lt_of_not_ge fun hi => (hc.large_jump hi).2.2 hd⟩
  exact .inl (h.lower_factor hc hp hd hq)

theorem First.short_first (h : First p q z) (hp : p≠2) :
    ∃ r t d, TopBase p r t ∧ p*r*t=p*q*z ∧ z≤t ∧ CrossLast p r t 1 d ∧
      (d<t^2 ∨ d<p*t) := by
  obtain ⟨r,t,ht,he,hz,_⟩ := h.top_base
  obtain ⟨d,hd⟩ := ht.toFirst.cross_last (by decide : 0<1) ht.hq.one_lt (.inr (by decide))
  refine ⟨r,t,d,ht,he,hz,hd,?_⟩
  rcases lt_or_ge r p with hh|hh
  · exact .inr (hd.right.trans_lt (Nat.mul_lt_mul_of_pos_right hh (by have := ht.hz;omega)))
  exact (ht.short_first hd (.inl hp) hh).imp_right And.right

end A211384Track20
#print axioms A211384Track20.First.short_first
#print axioms A211384Track20.TopBase.short_first
#print axioms A211384Track20.CrossLast.large_jump
#print axioms A211384Track20.TopBase.lower_factor
