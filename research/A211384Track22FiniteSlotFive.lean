import A211384Track22FiniteSlotMinimum

/-!
# Five odd factors for any prime pair with a small top multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slot_five (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hm : 2*multiplier (p*q*z)≤z) : FiveOdd z := by
  have hu := h.slot_cube hz hs hf hh
  have hc := (h.high_slot hz hs hf hh).1
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hi := Nat.mul_le_mul_right z (Nat.mul_le_mul hp hq)
  let y := (z+419)/420
  have hy : 6≤y ∧ 231*y<z ∧ z≤420*y ∧ 420*y<p*q*z := by unfold y;omega
  apply h.before.corner_five_odd hy.1 hy.2.2.2 hy.2.1 hy.2.2.1
  refine Nat.lt_of_le_of_lt ?_ (Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_right _ (by omega)))
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))
    (term_mono (by omega))

theorem slot_five_pay (hp : 3≤p) (hr : p<r) (hs : r<s) (ht : s<t) (hu : t<u)
    (hx : 0<x) :
    8*(p*(r*(s*(t*(u*x)))))≤a (r*(s*(u*x)))*a (r*(s*(t*x))) := by
  have h₁ := Nat.mul_le_mul (by omega : 4≤r) (Nat.mul_le_mul (by omega : 5≤s)
    (Nat.mul_le_mul (by omega : 6≤t) hx))
  have h₂ := Nat.mul_le_mul_left r (Nat.mul_le_mul_left s (Nat.mul_le_mul_right x hu.le))
  have hw := Nat.mul_le_mul (corner_linear (by omega : 15≤r*(s*(u*x))))
    (corner_linear (by omega : 15≤r*(s*(t*x))))
  have he := Nat.mul_le_mul (by decide : 8≤3*3)
    (Nat.le_trans hr.le (Nat.le_mul_of_pos_right r (Nat.mul_pos (by omega : 0<s) hx)))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (r*(s*(t*(u*x)))) he) (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hw))

theorem Prior.slot_five_odd (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu : t<u)
    (hx : 0<x) (hc : SpanFive p r s t u x) (he : d=p*(r*(s*(t*(u*x))))) (hn : d≤n) :
    8*d*modulus d≤a (d-1)^3 := by
  have hf := h.span_fee_high hp hr hs ht (Nat.mul_pos (by omega : 0<u) hx)
    hl hi hj hk he hn
  have hv := span_delete_five hp hr.large hs.large ht.large (by omega : 1<u) hx hc
  have hh := slot_five_pay hl hi hj hk hu hx
  rw [←he] at hv hh
  have ha : Q p (r*(s*(t*x)))*a (r*(s*(t*x)))≤a (d-1) := by
    rw [quot]
    apply term_mono
    have ht := lt_index (by omega : 1<u) (by
      repeat' first | apply Nat.mul_pos | omega : 0<p*(r*(s*(t*x))))
    rw [show u*(p*(r*(s*(t*x))))=d by rw [he];ac_rfl] at ht
    omega
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.mul_le_mul hh hv)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul hf ha))

end A211384Rounding
#print axioms A211384Rounding.Peak.slot_five
#print axioms A211384Rounding.slot_five_pay
#print axioms A211384Rounding.Prior.slot_five_odd
