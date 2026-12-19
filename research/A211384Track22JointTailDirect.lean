import A211384Track22JointTailStraight

/-!
# The bound with exponent eleven when the large prime exceeds twice the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.tail_limit_five (h : Peak 2 q (5*w)) (ho : ¬2∣5*w) (ht : ¬3∣q*w)
    (hb : Q 2 (5*w)≤b) (hz : JointSparse (5*w)) (hd : 1<d) (hh : 8*d≤q) (hs : 20≤q)
    (ha : 10*w≤q) (hm : a (q*(5*w))≤b*modulus (q*(5*w))) : Q 2 d≤b^11 := by
  apply Nat.le_of_not_lt
  intro hg
  have hw : 0<w := by omega
  have hl := Nat.le_mul_of_pos_right q hw
  have hb' := h.tail_base hb
  have hq := h.pair.right
  have he := h.before
  rw [Nat.mul_assoc 2 q,Nat.mul_left_comm q 5] at he
  have hc := h.joint_all ho hb
  rw [Nat.mul_left_comm q 5] at hc hm
  have hv := he.tail_five_step hs ho ht hc
  have hi : TailLinks 5 q w (b^3) := by
    intro x y hx hy hxy
    rcases hy with hy|hy
    · have hu := he.tail_straight hq ho ht hc hz hd hh hs hb' ha hg hx hy hxy
      have hu' := Nat.mul_lt_mul_of_pos_left hu (by omega : 0<q)
      rw [Nat.mul_left_comm q 10] at hu'
      have hn := Nat.mul_lt_mul_of_pos_left (hy.lt hw) (by omega : 0<q)
      have hy' := Nat.le_mul_of_pos_right q (Nat.pos_of_dvd_of_pos hx.dvd hw)
      exact he.five_transfer (by omega) (by omega) (by omega)
        (hc _ (by omega) (Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul_left q hx.dvd) 5))
        (hc _ (by omega) (Nat.mul_dvd_mul_left 5 (Nat.mul_dvd_mul_left q hy.dvd)))
        (fits_big (by omega) (by omega))
    obtain ⟨r,hr,hn,hrw⟩ := hx
    rw [hy,hrw]
    exact hv _ _ hr hn (by rw [←hrw];exact Nat.dvd_refl _)
  have hg' := Nat.lt_of_lt_of_le hg
    (he.tail_witness (by decide : 3≤5) (by omega : 0<q) (by omega) hd (by omega))
  have hk := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<b) (by decide : 6≤11))
    (Nat.le_of_lt hg')
  rw [show 6=3+3 by decide,Nat.pow_add] at hk
  have hj := he.tail_uniform (by omega) fivePrime hq (by omega) (by decide) hw
    (Nat.pow_pos (by omega)) hi hv hk hm
  exact Nat.not_le_of_lt (he.tail_five_order ha hw hb' hc hg') hj

theorem Peak.tail_direct (h : Peak 2 q z) (ho : ¬2∣z) (ht : 3∣z ∨ 5∣z)
    (hb : Q 2 z≤b) (hd : 1<d) (hh : 8*d≤q) (hs : 20≤q) (ha : 2*z≤q)
    (hm : a (q*z)≤b*modulus (q*z)) : Q 2 d≤b^11 := by
  have hb' := h.tail_base hb
  apply Nat.le_of_not_lt
  intro hg
  have hv := Nat.pow_le_pow_right (by omega : 0<b) (by decide : 2≤11)
  rw [Nat.pow_two] at hv
  have hz := h.joint_ceiling hd (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.mul_le_mul hb hb) hv) hg) (by omega)
  by_cases hp : 3∣z
  · obtain ⟨w,rfl⟩ := hp
    have hl : 0<w := by omega
    have hi := Nat.le_mul_of_pos_right (2*q) hl
    have hn : 3*q<2*q*(3*w) := by
      rw [Nat.mul_left_comm]
      omega
    exact Nat.not_le_of_lt hg (Nat.le_trans
      (h.before.tail_witness (by decide : 3≤3) (by omega) hn hd (by omega))
      (h.tail_limit_three ho hb hz (by omega) hm))
  obtain ⟨w,rfl⟩ := ht.resolve_left hp
  have hc : ¬3∣q*w := by
    have h₁ : ¬3∣q := by
      intro h₁
      rcases h.pair.right.factors _ h₁ with h₁|h₁ <;> omega
    intro h₂
    exact hp (Nat.dvd_mul_left_of_dvd ((threePrime.coprime_of_not_dvd h₁).dvd_of_dvd_mul_left h₂) _)
  exact Nat.not_le_of_lt hg (h.tail_limit_five ho hc hb hz hd hh hs (by omega) hm)

end A211384Rounding
#print axioms A211384Rounding.Peak.tail_limit_five
#print axioms A211384Rounding.Peak.tail_direct
