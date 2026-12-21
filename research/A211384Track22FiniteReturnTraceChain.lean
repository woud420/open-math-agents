import A211384Track22FiniteReturnTraceSum

/-!
# Every path along the prime divisors has to fit the predecessor bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_trace_chain (hz : 26≤z)
    (hq : z<q) (ho : 2∣z)
    (hw : StrictBefore (2*q*z))
    {l : List Nat} (hl : ∀ r∈l, 1<r) (hd : l.prod∣z-1) :
    Q 2 q+returnCostSum q l ≤ Q 2 (q*l.prod) := by
  induction l with
  | nil => simp [returnCostSum]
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
    rw [Nat.mul_left_comm q r, Nat.mul_comm r] at hu
    have hg := return_cost (by omega) (by omega) hu
    rw [returnCostSum,List.prod_cons,Nat.mul_left_comm q r,Nat.mul_comm r]
    omega

theorem Peak.return_trace_price (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    (hw : StrictBefore (2*q*z))
    {l : List Nat} (hl : ∀ r∈l, 1<r) (hd : l.prod∣z-1) :
    2*(Q 2 q+returnCostSum q l)*a (z-1)<Q 2 z*a z := by
  have ho := (h.return_tie_band hz hb hs hf he hq).1
  have hr := return_trace_chain hz (return_band_hq h.base hq) ho hw hl hd
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))
    (h.return_trace_edge hz hb hs hf ho hd).2.2

end A211384Rounding
#print axioms A211384Rounding.return_trace_chain
#print axioms A211384Rounding.Peak.return_trace_price
