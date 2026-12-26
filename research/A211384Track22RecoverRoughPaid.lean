import A211384Track22RecoverRoughSum

/-!
# A semiprime fall forces a quadratic increase between two earlier doubling quotients
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {h L : ℕ}

theorem PaidFall.small (hi : PaidFall z t i) (ht : FirstTie n z x y)
    (hw : RoughWindow z k L h) (hl : 2*t ≤ 3*z)
    (hr : r.Prime) (hs : s.Prime) (he : i = r*s) (hg : r ≤ s) :
    r < 3*2^(14*h) := by
  have hn := ht.floor
  have hx := hi.left
  have hy := hi.right
  have hz := ht.after_two
  have hj := step_le (show 3 ≤ i by omega)
  have hh := hi.jump.trans_le (Nat.mul_le_mul_left _
    (show a i-a (i-1) ≤ modulus i by omega))
  exact lt_of_not_ge fun ha =>
    hh.not_ge ((ht.rough_limit hw hx.le (by omega) hr hs he hg ha).trans (term_mono hy))

theorem PaidFall.primes (hi : PaidFall z t i) (hz : 1 < z) (hf : ¬ShiftTriple i) :
    LiftProduct i := by
  have hx := hi.left
  obtain ⟨r,s,hr,hs,hg,he⟩ := (pair_or_triple (by omega : 1 < i) hi.stays.1).resolve_right hf
  exact ⟨r,s,hr,hs,hg,he,Nat.lt_of_not_ge fun hh =>
    hi.stays.2 ⟨s,hs,r,hr.one_lt,hg,he,hh⟩⟩

theorem PaidFall.ratio (hi : PaidFall z (2*b) i)
    (ht : FirstTie n z x y) (hl : 4*b ≤ 3*z)
    (hs : ¬ ShiftTriple i) :
    Q 2 b ≤ 72*Q 2 i := by
  have hx := hi.left
  have hy := hi.right
  have hz := ht.after_two
  have hn := ht.floor
  have hm := ht.simple_modulus (by omega : 1 < i) (by omega) hy hs
  have hv := ratio_floor (by decide : 0 < 2) (by omega : 3 ≤ i)
  have hh := hi.fall
  have he : multiplier i ≤ Q 2 i := by unfold multiplier;omega
  have hg := hi.term.trans (Nat.mul_le_mul_left 18 ((multiplier_eq
    (by omega : 0 < i)).ge.trans (Nat.mul_le_mul he hm)))
  rw [←quot 2 b,Nat.mul_left_comm (Q 2 i) 4,←Nat.mul_assoc,←Nat.mul_assoc] at hg
  exact Nat.le_of_mul_le_mul_right hg (positive (by omega))

theorem FirstTie.paid_return (ht : FirstTie n z (2*z) (3*q)) (hi : PaidFall z t i)
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hb : (2*z+2)/3 ≤ b)
    (hv : 2*b ≤ t) (hl : 2*t ≤ 3*z) :
    Q 2 b * Q 2 i < 72*Q 2 z := by
  have hs := (ht.slow_base hp hz (by omega) hd).trans_le
    (Nat.mul_le_mul_left _ (term_mono hb))
  have hh := Nat.mul_lt_mul_of_pos_left hs (q_pos (by decide : 0 < 2) (by omega : 0 < b))
  rw [Nat.mul_left_comm (Q 2 b) 2,quot] at hh
  have he := Nat.mul_le_mul_left 2 ((term_mono hv).trans hi.term)
  have hx := Nat.mul_le_mul_left (Q 2 i) (hh.le.trans he)
  rw [Nat.mul_left_comm (Q 2 i) 2,Nat.mul_left_comm (Q 2 i) 18,quot,←Nat.mul_assoc,
    Nat.mul_comm (Q 2 i)] at hx
  have hy := hi.right
  have hw := (term_mono (by omega : 2*i ≤ 3*z)).trans_lt (ht.slow_middle hp hz hu hd)
  apply Nat.lt_of_mul_lt_mul_right (a:=a z)
  rw [Nat.mul_assoc 72,quot]
  omega

theorem FirstTie.paid_square (ht : FirstTie n z (2*z) (3*q)) (hi : PaidFall z (2*b) i)
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hb : (2*z+2)/3 ≤ b)
    (hl : 4*b ≤ 3*z) (hs : ¬ ShiftTriple i) :
    Q 2 b^2 < 5184*Q 2 z := by
  have hh := ht.paid_return hi hp hz hu hd hb le_rfl (by omega)
  have he := Nat.mul_le_mul_left (Q 2 b) (hi.ratio ht hl hs)
  rw [Nat.mul_left_comm] at he
  rw [sq,show 5184=72*72 by decide,Nat.mul_assoc]
  exact he.trans_lt (Nat.mul_lt_mul_of_pos_left hh (by decide))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.PaidFall.small
#print axioms A211384Rounding.LastFall.PaidFall.primes
#print axioms A211384Rounding.LastFall.PaidFall.ratio
#print axioms A211384Rounding.LastFall.FirstTie.paid_return
#print axioms A211384Rounding.LastFall.FirstTie.paid_square
