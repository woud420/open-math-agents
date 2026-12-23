import A211384Track22RecoverForce

/-!
# A prime successor in a binary recovery forces a large earlier composite jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem Miss.prime_square_growth (h : Miss n 2 x w b) (hu : Below 2 x w b)
    (hx : 5 ≤ x) (hi : x.Prime) (hr : 2*r+1 = x) (hb : 2*w ≤ b)
    (hp : (r+1).Prime) : a r*a r < a (2*r) := by
  obtain ⟨t,d,ht,_,_,_,he,_⟩ := h.prime_half hu hx hi hr hb hp
  have hs := (increases r).trans_le (Nat.le_mul_of_pos_left (a (r+1)) ht)
  rw [←quot]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (positive (by omega))

theorem Miss.prime_trace (h : Miss n 2 x w b) (hu : Below 2 x w b)
    (hi : x.Prime) (hr : 2*r+1 = x) (hb : 2*w ≤ b)
    (hp : (r+1).Prime) (ha : Prior n) (hn : x < n) (ht : 2^37 ≤ r) :
    ∃ p i u v, r < p*i ∧ p*i < x ∧ TieLeast p (p*i) ∧
      Factor i u ∧ Factor i v ∧ p < v ∧ v < u ∧ u < p*v ∧
      a r*a r < 2*r*(a (p*i)-a (p*i-1)) := by
  obtain ⟨p,i,u,v,h₁,h₂,h₃⟩ := crowded_jump ha ht (by omega)
    (h.prime_square_growth hu (by omega) hi hr hb hp)
  exact ⟨p,i,u,v,h₁,by omega,h₃⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Miss.prime_square_growth
#print axioms A211384Rounding.LastFall.Miss.prime_trace
