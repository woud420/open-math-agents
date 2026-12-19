import A211384Track22JointTailClose

/-!
# A large binary peak forces a comparably large prime in the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def TailFactor (q z : Nat) := ∃ r, IsPrime r ∧ r∣z ∧ q<10*r

theorem Peak.tail_factor (h : Peak 2 q z) (ho : ¬2∣z) (ht : 3∣z ∨ 5∣z)
    (hb : Q 2 z≤b) (hd : 1<d) (hh : 8*d≤q) (hs : 20≤q)
    (hm : a (q*z)≤b*modulus (q*z)) (hg : b^11<Q 2 d) : TailFactor q z := by
  have hb' := h.tail_base hb
  have hv := Nat.pow_le_pow_right (by omega : 0<b) (by decide : 2≤11)
  rw [Nat.pow_two] at hv
  have hz := h.joint_ceiling hd (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.mul_le_mul hb hb) hv) hg) (by omega)
  apply Classical.byContradiction
  intro he
  by_cases hp : 3∣z
  · obtain ⟨w,rfl⟩ := hp
    have hl : 0<w := by omega
    have hi := Nat.le_mul_of_pos_right (2*q) hl
    have hn : 3*q<2*q*(3*w) := by rw [Nat.mul_left_comm];omega
    have ha : WideTail 3 q w := by
      intro r hr _ hw
      have := Nat.le_of_not_gt (fun hy => he ⟨r,hr,Nat.dvd_mul_left_of_dvd hw _,hy⟩)
      omega
    exact Nat.not_le_of_lt hg (Nat.le_trans
      (h.before.tail_witness (by decide : 3≤3) (by omega) hn hd (by omega))
      (h.tail_wide_three ho hb hz hs ha hm))
  obtain ⟨w,rfl⟩ := ht.resolve_left hp
  have hc : ¬3∣q*w := by
    have h₁ : ¬3∣q := by
      intro h₁
      rcases h.pair.right.factors _ h₁ with h₁|h₁ <;> omega
    intro h₂
    exact hp (Nat.dvd_mul_left_of_dvd ((threePrime.coprime_of_not_dvd h₁).dvd_of_dvd_mul_left h₂) _)
  have ha : WideTail 5 q w := fun r hr _ hw =>
    Nat.le_of_not_gt (fun hy => he ⟨r,hr,Nat.dvd_mul_left_of_dvd hw _,hy⟩)
  exact Nat.not_le_of_lt hg (h.tail_wide_five ho hc hb hz hd hh hs ha hm)

theorem Peak.tail_factor_reset (h : Peak 2 q z) (ho : ¬2∣z) (ht : 3∣z ∨ 5∣z)
    (hd : 1<d) (hh : 8*d≤q) (hq : 20≤q) (hg : Q 2 z^11<Q 2 d)
    (hs : share 2 q z (a (z-1)+2)) (hf : (test 2 q z).fits (proposal a z 1 z)) :
    TailFactor q z := by
  have hz := h.base
  have hm := ((h.crossing (by omega)).triple_reset hs hf).2.2.2
  exact h.tail_factor ho ht (Nat.le_refl _) hd hh hq
    (Nat.le_trans (Nat.le_of_eq hm) (Nat.le_mul_of_pos_left _ (q_pos (by decide) (by omega)))) hg

theorem Peak.tail_factor_previous (h : Peak 2 q z) (ho : ¬2∣z) (ht : 3∣z ∨ 5∣z)
    (hd : 1<d) (hh : 8*d≤q) (hq : 20≤q) (hg : Q 2 z^11<Q 2 d)
    (hp : Q 2 (q*z)<Q 2 (q*z-1)) : TailFactor q z := by
  have hl := Nat.le_mul_of_pos_right q (by have := h.base;omega : 0<z)
  have hm := step_small (by omega : 3≤q*z) (Nat.le_refl _) hp
  exact h.tail_factor ho ht (Nat.le_refl _) hd hh hq
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (Nat.le_of_lt h.loss))) hg

end A211384Rounding
#print axioms A211384Rounding.Peak.tail_factor
#print axioms A211384Rounding.Peak.tail_factor_reset
#print axioms A211384Rounding.Peak.tail_factor_previous
