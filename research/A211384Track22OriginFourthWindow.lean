import A211384Track22OriginFourthTransfer

/-!
# A unique possible multiple and its two adjacent candidates
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def FourthWindow (P K R m u : Nat) :=
  K*u*R<P*R+72*m*K ∧ P*R<K*u*R+72*m*K

theorem FourthWindow.unique {P K R : Nat} (ha : FourthWindow P K R m u)
    (hb : FourthWindow P K R m v) (hc : 144*m≤R) : u=v := by
  have hl : 72*m*K+72*m*K≤K*R := by
    rw [←Nat.add_mul,←Nat.add_mul,Nat.mul_comm _ K]
    exact Nat.mul_le_mul_left _ hc
  have hd : ∀ i j : Nat, i<j → K*i*R+K*R≤K*j*R := by
    intro i j h
    rw [←Nat.add_mul,←Nat.mul_succ]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
  unfold FourthWindow at ha hb
  rcases Nat.lt_trichotomy u v with h|h|h
  · have := hd u v h
    omega
  · exact h
  have := hd v u h
  omega

theorem FourthWindow.endpoints {P K R : Nat} (ha : FourthWindow P K R m u)
    (hd : K*d≤P) (he : P≤K*(d+1)) :
    FourthWindow P K R m d ∨ FourthWindow P K R m (d+1) := by
  unfold FourthWindow at ha ⊢
  by_cases h : u≤d
  · have := Nat.mul_le_mul_right R (Nat.mul_le_mul_left K h)
    have := Nat.mul_le_mul_right R hd
    omega
  have := Nat.mul_le_mul_right R (Nat.mul_le_mul_left K (show d+1≤u by omega))
  have := Nat.mul_le_mul_right R he
  omega

theorem FourthWindow.neighbors {P K R : Nat} (ha : FourthWindow P K R m u)
    (hk : 0<K) : FourthWindow P K R m (P/K) ∨ FourthWindow P K R m (P/K+1) := by
  apply ha.endpoints (Nat.mul_div_le P K)
  rw [Nat.mul_succ]
  have := Nat.mod_lt P hk
  have := Nat.mod_add_div P K
  omega

end A211384Rounding
#print axioms A211384Rounding.FourthWindow.unique
#print axioms A211384Rounding.FourthWindow.endpoints
#print axioms A211384Rounding.FourthWindow.neighbors
