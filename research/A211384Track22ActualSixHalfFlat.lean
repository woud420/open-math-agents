import A211384Track22ActualSixHalfStep

/-!
# An exact earlier-quotient equivalence and a three-way test
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.half_test_iff (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1) :
    a s = a (s-1)+1 ↔ Q 2 (s-1)+a (z-1)=2*Q 2 z ∧ Q 2 s = Q 2 (s-1) := by
  have ht := (h.six_half_span hp hz hu hf hs).1
  constructor
  · intro hj
    obtain ⟨hl,hh⟩ := h.half_unit hp hz hu hf hs hj
    exact ⟨by omega,hl⟩
  rintro ⟨hl,he⟩
  have hh := flat_width he.symm
  change stepTwo s = _ at hh
  have hv : Q 2 s*1 = Q 2 s*(a s-a (s-1)) := by rw [←hh,Nat.mul_one];omega
  have := Nat.eq_of_mul_eq_mul_left (q_pos (by decide : 0 < 2) (by omega : 0 < s)) hv
  omega

theorem FirstTilt.half_split (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (he : ¬ Earlier n) (hc : ¬s.Prime) :
    (Q 2 s = Q 2 (s-1) ∧ 2*Q 2 s + a (z-1) ≤ 2*Q 2 z ∧ Q 2 s ∣ stepTwo s) ∨
    (Q 2 s < Q 2 (s-1) ∧ a (s-1)+stepTwo s ≤ Q 2 s*modulus s) := by
  obtain ⟨hw,_,_,_,hl⟩ := h.six_half_span hp hz hu hf hs
  have hn := h.six_eq
  have hu' := fee_bound he (s-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s),fee,if_pos ⟨by omega,by omega,hc⟩] at hu'
  rcases hl.eq_or_lt with hd|hd
  · have hh := flat_width hd.symm
    change stepTwo s = _ at hh
    have hm := Nat.mul_le_mul_left (Q 2 s) (by omega : 2 ≤ a s-a (s-1))
    rw [Nat.mul_comm _ 2] at hm
    exact .inl ⟨hd,by omega,⟨_,hh⟩⟩
  have hb := half_step_identity hd.le
  have ha := Nat.le_mul_of_pos_left (a (s-1)) (by omega : 0 < Q 2 (s-1)-Q 2 s)
  have hk := step_le (show 3 ≤ s by omega)
  exact .inr ⟨hd,le_trans (by omega : _ ≤ Q 2 s*(a s-a (s-1)))
    (Nat.mul_le_mul_left _ (by omega))⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.half_test_iff
#print axioms A211384Rounding.LastFall.FirstTilt.half_split
