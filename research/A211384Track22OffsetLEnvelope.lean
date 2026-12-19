import A211384Track22OffsetLOrder

/-!
# A comparison for arbitrary lower multiples and an upper odd factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- The lower orbit grows by at least the same power at all multiples of z.
Only the single upper term d needs exact control. -/
theorem OffsetFlat.compare (h : OffsetFlat z w) (hn : Prior n) (hz : 1<z)
    (hx : 0<x) (hy : 0<y) (hc : 1<c) (hd : 1<d)
    (hx' : x*z≤b) (hy' : y*z≤b) (hc' : c≤b) (hd' : d≤b)
    (hh : x*z*(y*z)<c*d) (hw : 576*b^5≤w) (hl : w*z<n)
    (hu : (¬2∣d) ∨ (∃ e, ¬2∣e ∧ (d=e*z ∨ d=2*(e*z)))) :
    a (x*z)*a (y*z)<a c*a d := by
  obtain ⟨j,hm,hr⟩ := offset_power_fit (by omega : 0<b)
  have hv : 3^j*(3^j*b)≤w := by
    rw [←Nat.mul_assoc]
    have hi := Nat.mul_le_mul_right b (Nat.mul_le_mul hr hr)
    have he : 24*b*b*(24*b*b)*b=576*b^5 := by
      rw [show 5=2+2+1 by decide,Nat.pow_succ,Nat.pow_add,Nat.pow_two]
      rw [Nat.mul_assoc 24 b b,Nat.mul_mul_mul_comm 24 (b*b) 24, Nat.mul_assoc (24*24)]
    rw [he] at hi
    exact Nat.le_trans hi hw
  have h₁ := Nat.le_mul_of_pos_left (3^j*b) (Nat.pow_pos (by decide : 0<3) (n:=j))
  have h₂ := Nat.le_mul_of_pos_right w (by omega : 0<z)
  have h₃ := Nat.mul_le_mul_left (3^j) (Nat.mul_le_mul_left (3^j) hd')
  have h₄ : 3^(j+j)*d≤w := by rw [Nat.pow_add,Nat.mul_assoc];omega
  have h₅ := Nat.mul_le_mul_left (3^j) hx'
  have h₆ := Nat.mul_le_mul_left (3^j) hy'
  apply hn.offset_order (Nat.mul_pos hx (by omega : 0<z)) (Nat.mul_pos hy (by omega : 0<z))
    hc hx' hy' hc' hh hm (by omega)
    (hn.tri_repeat (by decide : 0<3) (by decide) hz hx (by omega : 3^j*(x*z)<n))
    (hn.tri_repeat (by decide : 0<3) (by decide) hz hy (by omega : 3^j*(y*z)<n))
  rw [←Nat.mul_assoc,←Nat.pow_add,←Nat.mul_assoc (Q 3 z^j),←Nat.pow_add]
  rcases hu with ho|⟨e,ho,he⟩
  · exact h.upper hn (by omega) hd ho h₄ hl
  have hi : 0<e := by omega
  have hs := Nat.le_mul_of_pos_right e (by omega : 0<z)
  have ht := Nat.mul_le_mul_left (3^(j+j)) (by omega : e≤d)
  rcases he with rfl|rfl
  · exact Nat.le_of_eq (h.power hi ho (by omega))
  exact Nat.le_of_eq (h.double_power hi ho (by omega))

end A211384Rounding
#print axioms A211384Rounding.OffsetFlat.compare
