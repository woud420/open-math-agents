import A211384Track22FiniteSlotPair

/-!
# Two earlier terms for odd and even five-prime moduli
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.slot_pair_five (h : Prior n) (hr : 3≤r) (hs : r<s) (ht : s<t)
    (hu : t<u) (hl : 7≤t) (hx : 0<x) (hc : SpanFive 2 r s t u x)
    (he : d=2*(r*(s*(t*(u*x))))) (hn : d≤n) :
    a (r*(s*(u*x)))*a (r*(s*(t*x)))*modulus d≤a (d-1)^3 := by
  have hy := Nat.mul_pos (by omega : 0<u) hx
  have hv := Nat.mul_pos (by omega : 0<t) hx
  have hw := Nat.mul_pos (by omega : 0<t) hy
  have hz := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hw)
  have h₁ := h.slot_pair hr hl (by omega) (Nat.mul_pos (by omega : 0<s) hy)
    (by rw [Nat.mul_left_comm t s];exact he) hn
  have h₂ := h.slot_pair (by omega : 3≤s) (by omega : 7≤u) (by omega)
    (Nat.mul_pos (by omega : 0<r) hv) (by rw [he];ac_rfl) hn
  rw [Nat.mul_left_comm t s] at h₁
  rw [Nat.mul_left_comm u r,Nat.mul_left_comm u t,Nat.mul_left_comm s r] at h₂
  have h₃ := span_delete_five twoPrime (by omega) (by omega) (by omega) (by omega) hx hc
  rw [←he,spanFee] at h₃
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h₃) (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (term_mono (by omega : r*(s*(t*(u*x)))≤d-1))))

theorem Prior.slot_pair_odd (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu : t<u)
    (hx : 0<x) (hc : SpanFive p r s t u x) (he : d=p*(r*(s*(t*(u*x))))) (hn : d≤n) :
    a (r*(s*(u*x)))*a (r*(s*(t*x)))*modulus d≤a (d-1)^3 := by
  have hf := h.span_fee_high hp hr hs ht (Nat.mul_pos (by omega : 0<u) hx)
    hl hi hj hk he hn
  have hv := span_delete_five hp hr.large hs.large ht.large (by omega : 1<u) hx hc
  rw [←he] at hv
  have ha : Q p (r*(s*(t*x)))*a (r*(s*(t*x)))≤a (d-1) := by
    rw [quot]
    apply term_mono
    have ht := lt_index (by omega : 1<u) (by
      repeat' first | apply Nat.mul_pos | omega : 0<p*(r*(s*(t*x))))
    rw [show u*(p*(r*(s*(t*x))))=d by rw [he];ac_rfl] at ht
    omega
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hv)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul hf ha))

end A211384Rounding
#print axioms A211384Rounding.Prior.slot_pair_five
#print axioms A211384Rounding.Prior.slot_pair_odd
