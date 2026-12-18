import A211384Track20FirstCrossLast

/-!
# A lower bound on the crossing jump and an upper bound on any prime-power base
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

theorem CrossLast.weight (h : CrossLast p q z m d) (hk : 0<k)
    (hl : p*k≤ m) (ho : ¬2∣p ∨ ¬2∣k) :
    a (k*z)<a d-a (d-1) ∧ a (k*z)<M d ∧ ¬d.Prime := by
  have h₀ : p*k*z<d := (Nat.mul_le_mul_right z hl).trans_lt h.index
  have hp := h.source.hp.pos
  have hq := h.source.hq.pos
  have hz := h.source.hz
  have h₁ : p*k*z<p*q*z := h₀.trans_le (h.right.trans (by
    rw [mul_assoc];exact Nat.le_mul_of_pos_left _ hp))
  have h₂ := Nat.mul_le_mul_right (a (k*z)) (mono_product h.source.prior hp hz hk ho h₁)
  rw [←mult_eq,←mul_assoc] at h₂
  have h₃ := (h₂.trans_lt (increasing h₀)).trans_le ((Nat.le_add_right _ p).trans h.cost)
  have h₄ := Nat.lt_of_mul_lt_mul_left h₃
  refine ⟨h₄,h₄.trans_le (greedy d h.size),?_⟩
  intro hd
  have h₅ := OMA.A211384.prime_increment d h.size hd
  have h₆ := (hz.trans_le (Nat.le_mul_of_pos_left z hk)).trans_le (increasing.id_le (k*z))
  omega

theorem CrossLast.power (h : CrossLast p q z m d) (hk : 0<k)
    (hl : p*k≤ m) (ho : ¬2∣p ∨ ¬2∣k)
    (hr : r.Prime) (he : d=r^(i+1)) :
    k*z<r^i ∧ r*k<q ∧ mult r (r^i)< mult p z := by
  have h₀ := A211384Prong.power_modulus hr i
  rw [←he] at h₀
  have h₁ := ((h.weight hk hl ho).2.1).trans_le h₀
  have h₂ : k*z<r^i := increasing.lt_iff_lt.mp h₁
  have h₃ := Nat.mul_lt_mul_of_pos_left h₂ hr.pos
  rw [←pow_succ',←he,←mul_assoc] at h₃
  have h₄ := h.cost.trans (Nat.mul_le_mul_left _ ((greedy d h.size).trans h₀))
  have hp := h.source.hp.pos
  have h₅ : a d< mult p z*a (r^i) := by omega
  rw [he,pow_succ',mult_eq] at h₅
  exact ⟨h₂,Nat.lt_of_mul_lt_mul_right (h₃.trans_le h.right),Nat.lt_of_mul_lt_mul_right h₅⟩

theorem CrossLast.odd_power (h : CrossLast p q z (q-1) d)
    (hp : p≠2) (hl : p<q) (hr : r.Prime) (he : d=r^(i+1)) :
    r*((q-1)/p)<q ∧ r<2*p ∧ mult r (r^i)< mult p z := by
  have h₀ := h.source.hp.pos
  have h₁ := h.source.hp.eq_two_or_odd
  have hk : 1≤(q-1)/p := (Nat.le_div_iff_mul_le h₀).mpr (by omega)
  obtain ⟨_,h₂,h₃⟩ := h.power hk (Nat.mul_div_le (q-1) p) (.inl (by omega)) hr he
  refine ⟨h₂,?_,h₃⟩
  by_contra! hs
  have ht := Nat.mul_le_mul_right ((q-1)/p) hs
  have hu := Nat.le_mul_of_pos_right p hk
  have hv := Nat.mod_add_div (q-1) p
  have hw := Nat.mod_lt (q-1) h₀
  rw [mul_assoc] at ht
  omega

end A211384Track20
#print axioms A211384Track20.CrossLast.weight
#print axioms A211384Track20.CrossLast.power
#print axioms A211384Track20.CrossLast.odd_power
