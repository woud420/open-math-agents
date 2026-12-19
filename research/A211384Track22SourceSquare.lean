import A211384Track22SourceDiagonal

/-!
# At repeated scales only the diagonal pairs matter
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def DiagCap (p z b : Nat) :=
  ∀ r x, IsPrime r → r≠p → z=r*x →
    lossDiv p p x∣b*(Q r x*K r (p*p*x))

theorem debt_middle (hi : 0<i) (hj : 0<j)
    (ha : pairDebt p q z i i∣b) (hb : pairDebt p q z j j∣b) :
    pairDebt p q z i j∣b := by
  have h₁ := (residual_spec (Nat.mul_pos (positive hi) (positive hi))).mp ha
  have h₂ := (residual_spec (Nat.mul_pos (positive hj) (positive hj))).mp hb
  apply (residual_spec (Nat.mul_pos (positive hi) (positive hj))).mpr
  rw [←Nat.gcd_mul_lcm (a i) (a j),←Nat.lcm_mul_left]
  exact Nat.lcm_dvd
    (Nat.dvd_trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left ..) _) h₁)
    (Nat.dvd_trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right ..) _) h₂)

theorem inherited_square (hp : IsPrime p) (hz : 0<z) :
    inherited p p z∣b ↔ DiagCap p z b := by
  have hp' := hp.large
  have hv : 0<p := by omega
  have aux (r x : Nat) (hr : IsPrime r) (he : z=r*x) :
      pairDebt p p z (p*x) (p*x)∣b ↔ lossDiv p p x∣b*(Q r x*K r (p*p*x)) := by
    have hx := Nat.pos_of_mul_pos_left (he ▸ hz : 0<r*x)
    rw [he,debt_same hv hv hr.large hx,residual_spec (loss_pos hv hx)]
  rw [inherited_iff hp hp hz]
  constructor
  · intro hh r x hr hn he
    exact (aux r x hr he).mp (hh r r x x hr hr hn hn he he)
  intro hh r s x y hr hs hn hm he hf
  exact debt_middle (Nat.mul_pos hv (Nat.pos_of_mul_pos_left (he ▸ hz : 0<r*x)))
    (Nat.mul_pos hv (Nat.pos_of_mul_pos_left (hf ▸ hz : 0<s*y)))
    ((aux r x hr he).mpr (hh r x hr hn he)) ((aux s y hs hf).mpr (hh s y hs hm hf))

end A211384Rounding
#print axioms A211384Rounding.debt_middle
#print axioms A211384Rounding.inherited_square
