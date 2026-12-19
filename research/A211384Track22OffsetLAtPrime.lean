import A211384Track22OffsetLTail

/-!
# The two neighbors of an odd prime violate strict logarithmic concavity
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_prime_bend (hp : IsPrime p) (hl : 3≤p) :
    a p*a p < a (p-1)*a (p+1) := by
  have ho := odd_prime_not_even hp hl
  have he := prime_step hp hl
  have h₁ := divides (by omega : 2∣p-1)
  have h₂ := divides (by omega : 2∣p+1)
  rw [show a 2=3 by decide] at h₁ h₂
  have h₃ := increases p
  have h₄ := above (by omega : 1<p-1)
  have hu := Nat.mul_le_mul_left (a (p-1))
    (by omega : a (p-1)+3≤a (p+1))
  rw [Nat.mul_add] at hu
  rw [he,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem Prior.offset_scale_self (h : Prior n)
    (hx : 1<x) (hn : 3^j*x<n) (he : Q 3 x=r) :
    r^j*a x≤a (3^j*x) := by
  have hh := h.tri_repeat (by decide : 0<3) (by decide) hx (by decide : 0<1)
    (by rw [Nat.one_mul];exact hn : 3^j*(1*x)<n)
  rw [he,Nat.one_mul] at hh
  exact hh

theorem OffsetFlat.bend (h : OffsetFlat z w) (hn : Prior n) (hz : 0<z)
    (hp : IsPrime p) (hl : 3≤p) (hb : p+1≤b) (hw : 576*b^5≤w) (ht : w*z<n)
    (h₁ : Q 3 (p-1)=Q 3 z) (h₂ : Q 3 (p+1)=Q 3 z) : False := by
  obtain ⟨j,hm,hr⟩ := offset_power_fit (by omega : 0<b)
  have hv : 3^j*(3^j*b)≤w := by
    rw [←Nat.mul_assoc]
    have hi := Nat.mul_le_mul_right b (Nat.mul_le_mul hr hr)
    have he : 24*b*b*(24*b*b)*b=576*b^5 := by
      rw [show 5=2+2+1 by decide,Nat.pow_succ,Nat.pow_add,Nat.pow_two]
      rw [Nat.mul_assoc 24 b b,Nat.mul_mul_mul_comm 24 (b*b) 24, Nat.mul_assoc (24*24)]
    rw [he] at hi
    exact Nat.le_trans hi hw
  have h₃ := Nat.le_mul_of_pos_left (3^j*b) (Nat.pow_pos (by decide : 0<3) (n:=j))
  have h₄ := Nat.le_mul_of_pos_right w hz
  have h₅ := Nat.mul_le_mul_left (3^j) (Nat.mul_le_mul_left (3^j) (by omega : p≤b))
  have h₆ := Nat.mul_le_mul_left (3^j) (by omega : p-1≤b)
  have h₇ := Nat.mul_le_mul_left (3^j) hb
  have hc : (p-1)*(p+1)<p*p := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    have := Nat.le_mul_of_pos_right p (by omega : 0<p)
    omega
  apply Nat.not_lt_of_ge (Nat.le_of_lt (offset_prime_bend hp hl))
  apply hn.offset_order (by omega) (by omega) hp.large (by omega) hb (by omega) hc hm
    (by omega) (hn.offset_scale_self (by omega) (by omega : 3^j*(p-1)<n) h₁)
    (hn.offset_scale_self (by omega) (by omega : 3^j*(p+1)<n) h₂)
  rw [←Nat.mul_assoc,←Nat.pow_add,←Nat.mul_assoc (Q 3 z^j),←Nat.pow_add]
  exact h.upper hn hz hp.large (odd_prime_not_even hp hl)
    (by rw [Nat.pow_add,Nat.mul_assoc];omega) ht

end A211384Rounding
#print axioms A211384Rounding.offset_prime_bend
#print axioms A211384Rounding.Prior.offset_scale_self
#print axioms A211384Rounding.OffsetFlat.bend
