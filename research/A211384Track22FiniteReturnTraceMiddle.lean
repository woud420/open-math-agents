import A211384Track22FiniteReturnTraceLower

/-!
# Balancing each denominator against the size of the predecessor gap
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_trace_middle (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    (hw : StrictBefore (2*q*z))
    (hd : d∣Q 2 q) (hu : d∣Q z (q-1)) :
    2*(Q 2 z*tieGap q z^2+(z-1).primeFactorsList.length*d)*a (z-1)<
      Q 2 z*a z*tieGap q z := by
  obtain ⟨_,hl,hg,_⟩ := h.return_tie_band hz hb hs hf he hq
  have hv := Nat.prod_primeFactorsList (by omega : z-1≠0)
  have hp (r : Nat) (hr : r∈(z-1).primeFactorsList) : 1<r :=
    (Nat.prime_of_mem_primeFactorsList hr).one_lt
  have hh := h.return_trace_price hz hb hs hf he hq hw hp hv.dvd
  have ht := return_trace_lower h.pair.right.large h.base hl hd hu hv.dvd
  have hi := Nat.mul_le_mul_right (tieGap q z) hg
  rw [Nat.pow_two,←Nat.mul_assoc (Q 2 z)]
  have hx := Nat.mul_lt_mul_of_pos_right hh hl
  rw [Nat.mul_right_comm _ (a _),Nat.mul_assoc 2,Nat.add_mul] at hx
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.add_le_add hi ht))) hx

theorem return_trace_am (hv : 2*(k*t^2+b)*y<k*x*t) :
    16*b*y^2<k*x^2 := by
  have hh : 4*(k*t^2)*b≤(k*t^2+b)^2 := by nlinarith [sq_nonneg ((k*t^2:ℤ)-b)]
  have hm := Nat.pow_lt_pow_left hv (by decide : 2≠0)
  apply Nat.lt_of_mul_lt_mul_left (a:=k*t^2)
  refine Nat.lt_of_le_of_lt ?_ (Nat.lt_of_lt_of_le hm (Nat.le_of_eq (by ring)))
  calc
    _ = 4*(4*(k*t^2)*b)*y^2 := by ring
    _ ≤ 4*(k*t^2+b)^2*y^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
    _ = _ := by ring

end A211384Rounding
#print axioms A211384Rounding.Peak.return_trace_middle
#print axioms A211384Rounding.return_trace_am
