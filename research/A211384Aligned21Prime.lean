import A211384Aligned21Charge
import A211384EdgeSemiReset

/-!
# Prime factors and the increase before the terminal index
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem prime_charge (h : Aligned n p q l V) (hl : r*s=l+1)
    (hs : s.Prime)
    (hw : a (s*p-1)<a (s*(p-1))+mult s (p-1)) :
    mult s p < mult s (p-1)+a s ∧
    (mult s (p-1)< mult s p → mult s (p-1)^2 < (V+1)*a s) := by
  have hp := h.odd
  have hv := hs.two_le
  rw [mult_eq] at hw
  have h₂ : a (s*p-1)< mult s (p-1)*a p := by
    rw [OMA.A211384.prime_increment _ hp h.left,mul_add,mul_one];omega
  have h₃ := Nat.le_of_dvd (Nat.mul_pos (pos _ hs.pos) (pos _ h.left.pos))
    ((A211384Edge.semi_upper hs h.left).trans (Nat.lcm_dvd_mul ..))
  have h₄ := greedy (s*p) (hp.trans (Nat.le_mul_of_pos_left _ hs.pos))
  have h₅ : mult s p< mult s (p-1)+a s := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a p)
    rw [←mult_eq,add_mul];omega
  refine ⟨h₅,?_⟩
  intro hh
  have h₆ := (h.rise_cost hl hh).1
  have h₇ := Nat.mul_lt_mul_of_pos_left (show mult s p-mult s (p-1)<a s by omega)
    (show 0<V+1 by omega)
  rw [sq]
  exact (Nat.mul_le_mul_left _ hh.le).trans_lt (h₆.trans_lt h₇)

theorem prime_short (h : Aligned n p q l V) (hl : r*s=l+1)
    (hs : s.Prime)
    (hw : a (s*p-1)<a (s*(p-1))+mult s (p-1))
    (hb : (V+1)*a s ≤ mult s (p-1)^2) :
    mult s p=mult s (p-1) ∧ a s∣ mult s p := by
  have h₁ := (h.reverse_factor hl).2.1
  have h₂ := h₁.eq_or_lt.resolve_right fun hh => hb.not_gt ((h.prime_charge hl hs hw).2 hh)
  exact ⟨h₂.symm,scale_constant_dvd h.odd h.left h₂⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.prime_charge
#print axioms A211384Reflect19.Aligned.prime_short
