import A211384Track22OrbitTightToll

/-!
# Disjoint crossings charge the product of all inner growth ratios
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

inductive OrbitCharges (p i : Nat) : Nat → Nat → Nat → Nat → Prop
| empty {x y : Nat} (h : x ≤ y) : OrbitCharges p i x y 1 1
| next {x y j q u v : Nat} (c : OrbitCross p (i*j) q)
    (hj : 0 < j) (hl : x ≤ j*(q-1))
    (rest : OrbitCharges p i (j*q) y u v) :
    OrbitCharges p i x y (Q j (q-1)*u) (Q j q*v)

theorem OrbitTight.charges (h : OrbitTight p) (hi : 0 < i)
    (ht : OrbitCharges p i x y u v) (hp : p ≤ x)
    (hl : (p-1)*p ≤ i*x) (hr : i*y < p*p) :
    Q i y*v ≤ Q i x*u := by
  induction ht with
  | empty hs =>
    rw [Nat.mul_one, Nat.mul_one]
    exact h.order hp hs hl hr
  | @next x y j q u v c hj hs _ ih =>
    have ha := (h.inner c hi hj).2.2
    have hh := c.stop
    rw [Nat.mul_assoc] at hh
    have hm := Nat.mul_le_mul_left j (show q-1 ≤ q by omega)
    have hx := Nat.le_trans hs hm
    have he := h.order hp hs hl (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left i hm) hh)
    have hf := ih (Nat.le_trans hp hx) (Nat.le_trans hl (Nat.mul_le_mul_left _ hx)) hr
    have hg := Nat.mul_le_mul_right (Q j q) hf
    rw [Nat.mul_right_comm (Q i y), Nat.mul_right_comm (Q i (j*q)), ← ha] at hg
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.le_trans hg (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he))

end A211384Rounding
#print axioms A211384Rounding.OrbitTight.charges
