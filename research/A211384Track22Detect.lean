import A211384Track22Product

/-!
# In a large loss all proposals pass unless one side vanishes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t : Nat}


def exceptional (p z d : Nat) := Q p z=span p z d ∧ K p z<Q p z

theorem Crossing.positive_left (h : Crossing p q z) : 0<(test p q z).left := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hg : 0<G p q z := Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega))
  have ha := positive (Nat.mul_pos (show 0<p by omega) (show 0<q by omega))
  exact Nat.mul_pos hg (by omega)

theorem Crossing.high_top (h : Crossing p q z) (hs : 8*H p q z<G p q z) :
    8*H p q z ≤ T p q z := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hl := pair_pos (by omega : 0<p) (by omega : 0<q) (by omega : 0<z)
  have hi := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have hc : C p q z ∣ H p q z := by
    apply Nat.dvd_of_mul_dvd_mul_right hl
    rw [top_value hp hq hz,C,Nat.div_mul_cancel (pair_mod hp hq (by omega))]
    exact modulus_dvd (by omega)
  apply (round_ge (Nat.dvd_trans hc (Nat.dvd_mul_left ..))).mpr
  omega

theorem Crossing.test_twice (h : Crossing p q z)
    (hr : 15*H p q z≤2*T p q z) :
    ¬(test p q z).fits (2*a z) ↔
      exceptional p z (G p q z) ∨ exceptional q z (G p q z) := by
  have he := half_zero_iff h.hp h.hz (show G p q z∣Q p z from Nat.gcd_dvd_left ..)
  have hf := half_zero_iff h.hq h.hz (show G p q z∣Q q z from Nat.gcd_dvd_right ..)
  change ¬ (test p q z).left ≤ T p q z*(halfSide p z (G p q z)*halfSide q z (G p q z)*a z) ↔ _
  unfold exceptional
  rw [←he,←hf]
  constructor
  · intro hn
    by_cases hp : halfSide p z (G p q z)=0
    · exact Or.inl hp
    by_cases hq : halfSide q z (G p q z)=0
    · exact Or.inr hq
    apply False.elim
    apply hn
    apply Nat.le_trans h.reserve
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    have hu := Nat.mul_le_mul_left (H p q z) (Nat.mul_le_mul_right (a z)
      (half_product h.hp h.hq h.hz (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq)))
    rw [Nat.mul_assoc 2,Nat.mul_assoc 15,Nat.mul_left_comm (H ..) 2,
      Nat.mul_left_comm (H ..) 15,←Nat.mul_assoc 15] at hu
    rw [←Nat.mul_assoc 2 (T ..)]
    exact Nat.le_trans hu (Nat.mul_le_mul_right _ hr)
  intro hh hl
  have hv := h.positive_left
  rcases hh with hh|hh <;> simp [hh] at hl <;> omega

theorem proposal_limit (hi : 1<i) (hl : i≤z) (hd : d∣a i) :
    proposal a i d z≤2*a z := by
  have hu := gap (by omega : i-1≤i)
  have hf := budget_full (z:=z) (by omega : a (i-1)<a i) hd
  unfold proposal at hf ⊢
  rw [next_full (by omega : a (i-1)<a i)] at hf
  have := gap hl
  split at hf <;> omega

theorem Crossing.detect (h : Crossing p q z) (hs : 8*H p q z<G p q z)
    (hi : 1<i) (hl : i≤z) (hd : d∣a i) (hf : ¬(test p q z).fits (proposal a i d z)) :
    exceptional p z (G p q z) ∨ exceptional q z (G p q z) := by
  have hh := h.high_top hs
  apply (h.test_twice (by omega)).mp
  intro ht
  exact hf (Test.down ht proposal_pos (proposal_limit hi hl hd))

end A211384Rounding
#print axioms A211384Rounding.Crossing.positive_left
#print axioms A211384Rounding.Crossing.high_top
#print axioms A211384Rounding.Crossing.test_twice
#print axioms A211384Rounding.proposal_limit
#print axioms A211384Rounding.Crossing.detect
