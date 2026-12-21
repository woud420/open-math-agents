import A211384Track22FiniteOrbitFan

/-!
# Costs of triplings on a common multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_triples (h : Prior n) (hd : 1<d)
    (hi : 0< i) (hn : 3^k*(i*d)<n) :
    Q 3 d^k*a (i*d)≤a (3^k*(i*d)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hn
    have h₁ : Q 3 d≤Q 3 (3^k*(i*d)) := by
      rw [←Nat.mul_assoc]
      apply h.row (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) hi)
        hd (.inl (by decide))
      rwa [Nat.mul_assoc (3^k)]
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ',Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul h₁ (ih (by omega))) (le_of_eq (quot ..))

theorem Peak.orbit_trade (h : Peak 2 q z) (hz : 27≤z)
    (hg : Q q z*a (z-1)<6*Q q (z-1)) (hd : 1<d) (hi : 0< i)
    (hq : 2*(2^t*(m-1)+1)≤q) (hz' : 2*(2^t*(m-1)+1)≤z)
    (hm : 2≤m) (hy : m*(3^k*(i*d))≤q*z) (ht : q*z≤2^t*(m-1)*(i*d)) :
    Q 3 d^k≤orbitCeiling z^t := by
  have h₁ := h.orbit_fan_chain hz hg hq hz' hm hy
    (lt_of_lt_of_le hd (Nat.le_mul_of_pos_left _ hi)) ht
  have h₂ := Nat.le_mul_of_pos_left (3^k*(i*d)) (by omega : 0<m)
  have h₃ := Nat.mul_pos (by omega : 0<q) (by omega : 0<z)
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hi (by omega : 0<d)))
  exact le_trans (h.before.orbit_triples hd hi (by rw [Nat.mul_assoc];omega)) h₁

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_triples
#print axioms A211384Rounding.Peak.orbit_trade
