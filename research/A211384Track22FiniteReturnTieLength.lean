import A211384Track22FiniteReturnTieRow
import A211384Track22OffsetKStrict

/-!
# Accumulating the cost along a strict divisor chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- A strict divisor chain has to pay the same gcd at every link. -/
theorem Peak.return_tie_length (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^5≤q) (hj : a z≤4*a (z-1))
    (hw : StrictBefore (2*q*z))
    {l : List Nat} (hl : ∀ r∈l, 1<r) (hd : l.prod∣z-1) :
    Q 2 q+l.length*Nat.gcd (Q 2 q) (Q z (q-1)) ≤ Q 2 (q*l.prod) := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<5)) hq
  have ho := (h.return_tie_unit hz hb hs hf he hq hj).1
  induction l with
  | nil => simp
  | cons r l ih =>
    have hp := hl r (.head _)
    rw [List.prod_cons] at hd
    have ht := Nat.dvd_trans (Nat.dvd_mul_left l.prod r) hd
    have hv := ih (fun x hx=>hl x (.tail r hx)) ht
    have hx := Nat.pos_of_dvd_of_pos ht (by omega : 0<z-1)
    have hn := Nat.le_of_dvd (by omega : 0<z-1) hd
    have hh := Nat.le_mul_of_pos_right q hx
    have hi : ¬2∣r := fun h' => (by omega : ¬2∣z-1)
        (Nat.dvd_trans (Nat.dvd_mul_right_of_dvd h' l.prod) hd)
    have hu := hw.offset_row (by decide : 1<2) hp (by omega : 1<q*l.prod) (.inr hi)
      (by have := Nat.le_mul_of_pos_left (q*l.prod) (by omega : 0<r);omega)
      (by rw [Nat.mul_left_comm r q,←Nat.mul_assoc]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega : 0<2*q))
    rw [Nat.mul_left_comm r q] at hu
    obtain ⟨_,hm,_,ha,_⟩ := h.return_tie_row hz hb hs hf he hq hj ht
    obtain ⟨_,_,_,hc,_⟩ := h.return_tie_row hz hb hs hf he hq hj hd
    have hg := Nat.le_of_dvd (by omega) (Nat.dvd_sub hc ha)
    rw [List.prod_cons,List.length_cons,Nat.succ_mul]
    omega

theorem Peak.return_tie_chain (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^5≤q) (hj : a z≤4*a (z-1))
    (hw : StrictBefore (2*q*z))
    {l : List Nat} (hl : ∀ r∈l, 1<r) (hd : l.prod∣z-1) :
    2*(Q 2 q+l.length*Nat.gcd (Q 2 q) (Q z (q-1)))*a (z-1)<Q 2 z*a z :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (h.return_tie_length hz hb hs hf he hq hj hw hl hd)))
    (h.return_tie_row hz hb hs hf he hq hj hd).2.2.2.2

end A211384Rounding
#print axioms A211384Rounding.Peak.return_tie_length
#print axioms A211384Rounding.Peak.return_tie_chain
