import A211384Track22ActualNeighborWidth

/-!
# A crossing rule independent of all unknown lower quotients
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem prefix_alternative (hx : 2 ≤ x) (he : ¬Earlier n)
    (hi : (b+1)*a x ≤ a (p*(x+w))) :
    a x ≤ b*accumulated modulus x w ∨
    (b+1)*(a x + accumulated (fee n) x w) ≤ a (p*(x+w)) := by
  by_contra! hh
  have hl : b*(a x + accumulated modulus x w) < a (p*(x+w)) := by
    rw [Nat.add_mul,Nat.one_mul] at hi
    rw [Nat.mul_add]
    omega
  exact he (prefix_descent hx hl hh.2)

theorem prefix_crossing (h : Peak p q z) (hx : 2 ≤ x) (hy : x+2*z ≤ q*z)
    (hl : Q p x ≤ b) (hb : b < Q p z) :
    ∃ w, 0 < w ∧ w < 2*z ∧
      a (p*(x+w-1)) < (b+1)*a x ∧ (b+1)*a x ≤ a (p*(x+w)) := by
  obtain ⟨i,hi,hu,_,hc⟩ := recover_right h (by omega : 0 < x) hy hl hb
  have ht := Nat.mul_le_mul (by omega : b+1 ≤ Q p i) (term_mono hi.le)
  rw [quot] at ht
  have hv := Nat.mul_lt_mul_of_pos_right (by omega : Q p x < b+1)
    (positive (by omega : 0 < x))
  rw [quot] at hv
  have hs : ∃ j, (b+1)*a x ≤ a (p*j) := ⟨i,ht⟩
  let j := Nat.find hs
  have hj : (b+1)*a x ≤ a (p*j) := Nat.find_spec hs
  have hj' : j ≤ i := Nat.find_min' hs ht
  have hk : x < j := by
    by_contra! hf
    have := term_mono (Nat.mul_le_mul_left p hf)
    omega
  have hg : a (p*(j-1)) < (b+1)*a x :=
    lt_of_not_ge (Nat.find_min hs (by change j-1 < j;omega))
  exact ⟨j-x,by omega,by omega,by rw [Nat.add_sub_of_le hk.le];exact hg,
    by rw [Nat.add_sub_of_le hk.le];exact hj⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prefix_alternative
#print axioms A211384Rounding.LastFall.prefix_crossing
