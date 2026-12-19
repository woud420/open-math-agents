import A211384Track22Small

/-!
# A low doubling quotient propagates back one step under a tripling bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem step_le (hx : 3≤x) : a x≤a (x-1)+modulus x := by
  rw [recurrence hx,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem priced_step (hx : 3≤x) (hc : Q 2 x≤b) (hb : b<Q 2 (x-1)) :
    a x < (b+1)*modulus x := by
  have hl := Nat.mul_le_mul_right (a (x-1)) (show b+1≤Q 2 (x-1) by omega)
  have hu := Nat.mul_le_mul_right (a x) hc
  rw [quot] at hl hu
  have hv := gap (by omega : 2*(x-1)≤2*x)
  have hh := Nat.mul_le_mul_left (b+1) (step_le hx)
  rw [Nat.mul_add,Nat.add_mul b 1 (a x),Nat.one_mul] at hh
  omega

def price (t b : Nat) := b*((b+1)*small t)

theorem StrictBefore.back (h : StrictBefore n) (ht : 4≤t) (hb : Lower n 2 t b)
    (hx : 12<x) (hl : 2*x<n) (hc : Q 2 x≤b)
    (hg : price t b*a (x/2) ≤ a (3*(x/2))) : Q 2 (x-1)≤b := by
  apply Nat.le_of_not_lt
  intro hw
  have hv := h.thin ht hb hx hl hc
  have hm := hv.le (by omega)
  have hp := q_pos (by decide : 0<2) (by omega : 0<x)
  have ha := Nat.lt_of_lt_of_le (priced_step (by omega) hc hw) (Nat.mul_le_mul_left _ hm)
  have hi := Nat.mul_lt_mul_of_pos_left ha (by omega : 0<b)
  have hu := Nat.mul_le_mul_right (a x) hc
  rw [quot] at hu
  have hh := gap (by omega : 3*(x/2)≤2*x)
  rw [price,Nat.mul_assoc,Nat.mul_assoc] at hg
  omega

theorem StrictBefore.low_three (h : StrictBefore n) (ht : 4≤t) (hb : Lower n 2 t b)
    (hx : 3*t+3≤x) (hl : 2*x<n) (hc : Q 2 x≤b)
    (hg : ∀ y, x-1≤y → y≤x → price t b*a (y/2) ≤ a (3*(y/2))) : False := by
  have h₁ := h.back ht hb (by omega) hl hc (hg x (by omega) (by omega))
  have h₂ := h.back ht hb (by omega : 12<x-1) (by omega) h₁ (hg (x-1) (by omega) (by omega))
  rw [show x-1-1=x-2 by omega] at h₂
  have hm (z) (hs : x-2≤z) (hu : z≤x) (hb' : Q 2 z≤b) : ¬3∣z := by
    rintro ⟨r,hr⟩
    have hv := h.thin ht hb (by omega : 12<z) (by omega) hb' 3 r threePrime (by decide) hr
    omega
  have h₃ := hm x (by omega) (by omega) hc
  have h₄ := hm (x-1) (by omega) (by omega) h₁
  have h₅ := hm (x-2) (by omega) (by omega) h₂
  omega

end A211384Rounding
#print axioms A211384Rounding.step_le
#print axioms A211384Rounding.priced_step
#print axioms A211384Rounding.StrictBefore.back
#print axioms A211384Rounding.StrictBefore.low_three
