import A211384Track22OrbitTightFactor

/-!
# Counting disjoint crossings with unequal inner quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OrbitTight.toll (h : OrbitTight p) (c : OrbitCross p (i*j) q)
    (hi : 0 < i) (hj : 0 < j) (hd : Q j (q-1) ≠ Q j q) :
    Q i (j*q) < Q i (j*(q-1)) := by
  obtain ⟨_, ha, hb⟩ := h.inner c hi hj
  have := h.large
  have := c.large
  apply Nat.lt_of_le_of_ne ha
  intro he
  rw [he] at hb
  exact hd (Nat.eq_of_mul_eq_mul_left
    (q_pos hi (Nat.mul_pos hj (by omega : 0 < q-1))) hb)

inductive OrbitTolls (p i : Nat) : Nat → Nat → Nat → Prop
| empty {x y : Nat} (h : x ≤ y) : OrbitTolls p i x y 0
| next {x y j q n : Nat} (c : OrbitCross p (i*j) q)
    (hj : 0 < j) (hd : Q j (q-1) ≠ Q j q) (hl : x ≤ j*(q-1))
    (rest : OrbitTolls p i (j*q) y n) : OrbitTolls p i x y (n+1)

theorem OrbitTight.tolls (h : OrbitTight p) (hi : 0 < i)
    (ht : OrbitTolls p i x y n) (hp : p ≤ x)
    (hl : (p-1)*p ≤ i*x) (hr : i*y < p*p) : Q i y + n ≤ Q i x := by
  induction ht with
  | empty hs => exact h.order hp hs hl hr
  | @next x y j q n c hj hd hs _ ih =>
    have ha := h.toll c hi hj hd
    have hh := c.stop
    rw [Nat.mul_assoc] at hh
    have hm := Nat.mul_le_mul_left j (show q-1 ≤ q by omega)
    have hx := Nat.le_trans hs hm
    have := h.order hp hs hl (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left i hm) hh)
    have := ih (Nat.le_trans hp hx) (Nat.le_trans hl (Nat.mul_le_mul_left _ hx)) hr
    omega

end A211384Rounding
#print axioms A211384Rounding.OrbitTight.toll
#print axioms A211384Rounding.OrbitTight.tolls
