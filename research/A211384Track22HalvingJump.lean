import A211384Track22HalvingReserve

/-!
# An exact half or a fourfold jump at a binary peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JumpAlternative (p q z : Nat) :=
  (Q p z=2*Q p (q*z) ∧ multiplier (p*q*z)=1) ∨
    (BothLarge p q z ∧ 4*(a (z-1)+2)<a z ∧
      slots p q z*(4*(a (z-1)+2))<multiplier (p*q*z)*a z)

theorem Peak.binary_alternative (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2)) (hy : 2*G 2 q z≤a (z-1)) :
    JumpAlternative 2 q z := by
  have hc := h.crossing (by omega)
  rcases Nat.eq_or_lt_of_le hc.joint_half with he|he
  · exact .inl (hc.half_exact_top he)
  have hh := h.grid_binary hz hs hf he hy
  have ht := hc.both_reserve hs hf hh
  exact .inr ⟨hh,Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hc.slots_ge) ht),ht⟩

theorem Peak.binary_two_price (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2)) (hc : ¬ThreeDistinct z) :
    JumpAlternative 2 q z ∧ TopWindow 2 q z 1 ∧
    a z≤Q 2 (q*z)*a (z-1) ∧ 6*Q 2 z≤a (z-1) := by
  obtain ⟨hx,hy⟩ := h.binary_price hw hz (by omega) hs hf hc
  have hg : G 2 q z≤Q 2 z := Nat.le_of_dvd (q_pos (by decide) (by omega))
    (Nat.gcd_dvd_left ..)
  exact ⟨h.binary_alternative hz hs hf (by omega),
    h.top_window hz hs hf (by decide) (by rwa [Nat.one_mul]),hx,hy⟩

theorem Peak.binary_only_half (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2)) (hc : ¬ThreeDistinct z)
    (hj : a z≤4*(a (z-1)+2)) :
    Q 2 z=2*Q 2 (q*z) ∧ Q q z=2*Q q (2*z) ∧
    multiplier (2*q*z)=1 ∧ Q q z<Q q (z-1) := by
  rcases (h.binary_two_price hw hz hs hf hc).1 with ⟨he,hm⟩|⟨_,hh,_⟩
  · refine ⟨he,?_,hm,(h.halving_binary hz (by omega) hs hf).1⟩
    apply Nat.eq_of_mul_eq_mul_right (q_pos (by decide : 0<2) (by omega : 0<z))
    rw [Nat.mul_assoc,ratio_swap (by omega : 0<z),←Nat.mul_assoc,←he,Nat.mul_comm]
  exact False.elim (Nat.not_le_of_lt hh hj)

end A211384Rounding
#print axioms A211384Rounding.Peak.binary_alternative
#print axioms A211384Rounding.Peak.binary_two_price
#print axioms A211384Rounding.Peak.binary_only_half
