import A211384Track22OffsetLAtPrime

/-!
# A tripling cap makes every point of attainment comparable
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- The upper cap on every earlier row suffices to amplify any saturated pair. -/
def TripleCap (r w : Nat) := ∀ d, 1<d → d≤w → Q 3 d≤r

theorem TripleCap.power (h : TripleCap r w) (hd : 1<d) (hb : 3^j*d≤w) :
    a (3^j*d)≤r^j*a d := by
  induction j with
  | zero => rw [Nat.pow_zero,Nat.one_mul,Nat.pow_zero,Nat.one_mul];exact Nat.le_refl _
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hb
    have hh := Nat.le_mul_of_pos_left d (Nat.pow_pos (by decide : 0<3) (n:=j))
    have hx := Nat.mul_le_mul_right (a (3^j*d)) (h (3^j*d) (by omega) (by omega))
    rw [quot] at hx
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans hx (Nat.mul_le_mul_left _ (ih (by omega)))

theorem TripleCap.order (h : TripleCap r w) (hn : Prior n) (hx : 1<x) (hy : 1<y)
    (hc : 1<c) (hd : 1<d) (hx' : x≤b) (hy' : y≤b) (hc' : c≤b) (hd' : d≤b)
    (hh : x*y<c*d) (hw : 576*b^5≤w) (hl : w<n)
    (ha : Q 3 x=r) (hb : Q 3 y=r) : a x*a y<a c*a d := by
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
  have h₃ := Nat.mul_le_mul_left (3^j) (Nat.mul_le_mul_left (3^j) hd')
  have h₄ : 3^(j+j)*d≤w := by rw [Nat.pow_add,Nat.mul_assoc];omega
  have h₅ := Nat.mul_le_mul_left (3^j) hx'
  have h₆ := Nat.mul_le_mul_left (3^j) hy'
  apply hn.offset_order (by omega) (by omega) hc hx' hy' hc' hh hm (by omega)
    (hn.offset_scale_self hx (by omega : 3^j*x<n) ha)
    (hn.offset_scale_self hy (by omega : 3^j*y<n) hb)
  rw [←Nat.mul_assoc,←Nat.pow_add,←Nat.mul_assoc (r^j),←Nat.pow_add]
  exact h.power hd h₄

theorem TripleCap.same (h : TripleCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 3 z=r) (hi : 0<i) (hb : i*z≤b)
    (hw : 576*b^5≤w) (hl : w<n) : Q 3 (i*z)=r := by
  have hh := Nat.le_mul_of_pos_left z hi
  have hv := Nat.pow_le_pow_right (by omega : 0<b) (by decide : 1≤5)
  rw [Nat.pow_one] at hv
  exact Nat.le_antisymm (h _ (by omega) (by omega))
    (by rw [←hr];exact hn.row (by decide) hi hz (.inl (by decide)) (by omega))

end A211384Rounding
#print axioms A211384Rounding.TripleCap.power
#print axioms A211384Rounding.TripleCap.order
#print axioms A211384Rounding.TripleCap.same
