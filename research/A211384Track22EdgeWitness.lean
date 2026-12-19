import A211384Track22EdgeCap

/-!
# A witness at the last composite and two obstructions to the bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Crossing.edge_at (h : Crossing p q z)
    (hi : 1<i) (hl : i≤z) (hd : d∣a i)
    (hc : edgeCap p q z (proposal a i d z)) :
    z<2*i ∧ a i=a (i-1)+1 ∧ a z-(a i+(z-i))<d :=
  h.edge_witness hi hl hd (h.edge_cap_fail proposal_pos hc)

theorem Crossing.edge_base (h : Crossing p q z)
    (hc : edgeCap p q z (a (z-1)+2)) :
    a z=a (z-1)+1 ∧ ∀ d, 0<d → ¬(edge p q z).fits (proposal a z d z) := by
  have hz := h.hz
  have hf := h.edge_cap_fail (by omega) hc
  have hw := h.edge_witness (by omega : 1<z) (Nat.le_refl _) (Nat.one_dvd _) (by
    rwa [show proposal a z 1 z=a (z-1)+2 by unfold proposal next;omega])
  refine ⟨hw.2.1,?_⟩
  intro d hd hf'
  have hh := Nat.mod_lt (a (z-1)+1) hd
  exact hf (Test.down hf' (by omega) (by unfold proposal next;omega))

theorem Crossing.edge_remainder (h : Crossing p q z)
    (hh : 2*a (p*z-1)*(2*a (q*z-1)) ≤ a (p*q*z-1)*b)
    (hp : 2*a (p*z-1)*K q z ≤ a (p*q*z-1))
    (hq : K p z*(2*a (q*z-1)) ≤ a (p*q*z-1))
    (hb : b≤a z) :
    a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z) ∧
    a (p*q*z-1)<K p z*K q z*a z := by
  have hz := h.hz
  have ht := top_interior h.hp h.hq (by omega) h.drop
  have he : a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z) := by
    apply Classical.byContradiction
    intro hne
    by_cases hr : a (p*z)=modulus (p*z)
    · rw [hr,←pitch h.hp (by omega),Nat.mul_right_comm (K p z)] at ht
      exact Nat.not_le_of_lt ht (Nat.mul_le_mul_right _ (Nat.le_trans
        (Nat.mul_le_mul_left _ (twice_prev h.hq hz (fun h' => hne ⟨hr,h'⟩))) hq))
    by_cases hs : a (q*z)=modulus (q*z)
    · rw [hs,←pitch h.hq (by omega),←Nat.mul_assoc] at ht
      exact Nat.not_le_of_lt ht (Nat.mul_le_mul_right _ (Nat.le_trans
        (Nat.mul_le_mul_right _ (twice_prev h.hp hz hr)) hp))
    exact Nat.not_le_of_lt ht (Nat.le_trans
      (Nat.mul_le_mul (twice_prev h.hp hz hr) (twice_prev h.hq hz hs))
      (Nat.le_trans hh (Nat.mul_le_mul_left _ hb)))
  rw [he.1,he.2,←pitch h.hp (by omega),←pitch h.hq (by omega),Nat.mul_mul_mul_comm,
    ←Nat.mul_assoc] at ht
  exact ⟨he.1,he.2,Nat.lt_of_mul_lt_mul_right ht⟩

end A211384Rounding
#print axioms A211384Rounding.Crossing.edge_at
#print axioms A211384Rounding.Crossing.edge_base
#print axioms A211384Rounding.Crossing.edge_remainder
