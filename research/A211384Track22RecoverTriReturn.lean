import A211384Track22RecoverTriLimit

/-!
# A multiplicative lower bound on every return from the prime base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.tri_paid (h : FirstTie n z (2*z) (3*q)) (hp : q.Prime)
    (hz : 8838 ≤ z) (hu : 4*z ≤ 3*q) :
    180*Q 2 q < Q 2 (3*q) ∧
    (Q 2 z-Q 2 (3*q)+1)*(723*Q 2 q) < 4*(Q 2 z+1) := by
  obtain ⟨_,hd,hj,_⟩ := h.tri_chain (by omega)
  have hg := h.tri_wide hp hz hu
  have hs := immediate_cost (by decide : 0 < 2) (by omega : 3 ≤ 3*q)
    (show Q 2 z+1 ≤ Q 2 (3*q-1) by omega) (by omega)
  have ht := ((Nat.lt_add_of_pos_right (positive (by decide : 0 < 2))).trans_le hs).trans_le
    (Nat.mul_le_mul_left _ (show modulus (3*q) ≤ 4*a q from semi_mod threePrime (prime_iff.mpr hp)))
  rw [←quot 3 q,←Nat.mul_assoc,←Nat.mul_assoc (Q 2 z+1),Nat.mul_comm (Q 2 z+1) 4,
    show Q 2 z+1-Q 2 (3*q)=Q 2 z-Q 2 (3*q)+1 by omega] at ht
  have hv := Nat.lt_of_mul_lt_mul_right ht
  have hh := (Nat.mul_le_mul_left _ hg.le).trans_lt hv
  refine ⟨?_,hh⟩
  let d := Q 2 z-Q 2 (3*q)
  have he : d+Q 2 (3*q)=Q 2 z := by unfold d;omega
  have hc := double_record
  have hw := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 1473) (by omega : 3*1473 ≤ q) (by have := h.binary.1;omega)
  have ha := Nat.mul_le_mul_left d (by omega : 4 ≤ 723*Q 2 q)
  change (d+1)*(723*Q 2 q) < _ at hh
  rw [Nat.add_mul,Nat.one_mul] at hh
  rw [Nat.mul_comm d 4] at ha
  omega

theorem FirstTie.tri_recover (h : FirstTie n z (2*z) (3*q)) (hp : q.Prime)
    (hz : 8838 ≤ z) (hu : 4*z ≤ 3*q) (he : ¬Earlier n)
    (ht : 3*z ≤ t) (hl : t < 3*q) :
    180*Q 2 q < Q 2 t ∧ 180*Q 2 q < bothBounds n 2 q (Q 2 q) (t-q) := by
  have hh := (h.tri_paid hp hz hu).1
  obtain ⟨_,hd,hj⟩ := h.binary_band (by omega : z < q) le_rfl ht hl
  have hv := (h.all_returns (by omega : z < q) le_rfl ht hl he).2.1
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.tri_paid
#print axioms A211384Rounding.LastFall.FirstTie.tri_recover
