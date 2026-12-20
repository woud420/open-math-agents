import A211384Track22FiniteSevenExact

/-!
# Three quotients above the square of the least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.seven_odd_triple (h : Prior n) (hp : ¬2∣p) (hl : 3≤p)
    (hi : 1 < i) (hj : i ≤ j) (hk : j≤k) (hu : p*(p*(p*k))≤y) (hn : y<n) :
    Q p k*(Q p j*Q p i)*a i≤a y := by
  have hp' : 0<p := by omega
  have h₁ := Nat.mul_le_mul_left p (Nat.mul_le_mul_left p hk)
  have h₂ := Nat.le_mul_of_pos_left (p*(p*k)) hp'
  have h₃ := h.origin_join hp' (by omega : 1<j) hp' (.inl hp)
    (Nat.mul_le_mul_left p hj) (Nat.le_refl _) (by omega)
  have h₄ := h.origin_join hp' (by omega : 1<k) (Nat.mul_pos hp' hp') (.inl hp)
    (by rw [Nat.mul_assoc];exact h₁ : p*(p*j)≤p*p*k) (by rw [Nat.mul_assoc];exact hu) hn
  rw [Nat.mul_assoc,Nat.mul_assoc,quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h₃) h₄

end A211384Rounding
#print axioms A211384Rounding.Prior.seven_odd_triple
