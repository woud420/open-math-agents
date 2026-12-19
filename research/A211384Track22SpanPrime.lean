import A211384Track22SpanMesh
import A211384Track22LevelStrict

/-!
# A smaller quotient at the other prime and at its predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.prime_low (h : Peak p q z) (hc : ¬IsPrime z)
    (ho : p≠2 ∨ ¬2∣z) (he : a (q*z)=modulus (q*z)) :
    Q p q<Q p z := by
  obtain ⟨r,x,hr,_,hx,hu,_,hl,_⟩ := h.level_reset_strict hc ho he
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hx' : p≠2 ∨ ¬2∣x :=
    ho.imp_right fun hh hd=>hh (Nat.dvd_trans hd (by rw [hx];exact Nat.dvd_mul_left ..))
  have ht := Nat.mul_lt_mul_of_pos_left (lt_index hr.large (by omega : 0<x))
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  rw [←hx,Nat.mul_assoc p q x] at ht
  have hh := h.before.scale h.pair.left hq (by omega : 0<x) hx'
    (by rw [Nat.mul_comm x q];exact ht)
  rw [Nat.mul_comm x q] at hh
  exact Nat.lt_of_le_of_lt hh hl

theorem Peak.prime_back (h : Peak p q z) (hc : ¬IsPrime z)
    (ho : p≠2 ∨ ¬2∣z) (he : a (q*z)=modulus (q*z)) (hq : 3≤q) :
    Q p (q-1)*a (q-1)+a p≤Q p q*a q ∧
    (p*z≤q → Q p (q-1)<Q p z) := by
  have hp := h.pair.left.large
  have hz := h.base
  have hl := h.prime_low hc ho he
  have hh := block_gain (by omega : 0<p) (by omega : 0<q-1) (by omega : q-1≤q)
  rw [show q-(q-1)=1 by omega,Nat.one_mul,←quot,←quot] at hh
  refine ⟨hh,fun ht=>Nat.lt_of_not_ge fun hx=>Nat.not_le_of_lt hl ?_⟩
  have hd := Nat.le_mul_of_pos_right (Q p z) (positive (by omega : 0<z))
  rw [quot] at hd
  exact unit_carry (by omega) (by omega) (prime_step h.pair.right hq)
    (Nat.le_trans hd (term_mono ht)) hx

end A211384Rounding
#print axioms A211384Rounding.Peak.prime_low
#print axioms A211384Rounding.Peak.prime_back
