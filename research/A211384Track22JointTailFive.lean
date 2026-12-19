import A211384Track22JointTailFiveGap

/-!
# Effective cost of a reset at any odd multiple of five coprime to three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.tail_five (h : Prior (2*(5*(q*w)))) (hq : IsPrime q)
    (ho : ¬2∣5*w) (ht : ¬3∣q*w) (hc : JointLow b (5*(q*w)))
    (hz : JointSparse (5*w)) (hd : 1<d) (hh : 4*d≤q) (hs : 20≤q) (hg : b*b<Q 2 d)
    (ha : b*a w<Q 2 d) (hf : b*Q 5 w*b^3<Q 2 d) :
    TailGaps 5 w ∧ TailLinks 5 q w (b^3) := by
  have hw : 0<w := by omega
  have he {x y : Nat} := h.tail_five_adjacent (x:=x) (y:=y) hq ho ht hc hz hd hh hs hg ha hf
  have hv : ∀x, Removed 5 w x → ∃r, 7≤r ∧ w=r*x := by
    rintro x ⟨r,hr,hn,hh⟩
    exact ⟨r,tail_seven (by omega) (fun h => ht (Nat.dvd_mul_left_of_dvd h _))
      hr hn ⟨_,hh⟩,hh⟩
  constructor
  · intro x y hx hy hl
    rcases hy with hy|hy
    · have := he hx hy hl
      omega
    obtain ⟨r,hr,hrw⟩ := hv x hx
    have := Nat.mul_le_mul_right x hr
    omega
  intro x y hx hy hl
  have hu := Nat.le_mul_of_pos_right q (Nat.pos_of_dvd_of_pos hx.dvd hw)
  have hi := Nat.mul_lt_mul_of_pos_left hl (by omega : 0<q)
  rcases hy with hy|hy
  · have hn := Nat.mul_lt_mul_of_pos_left (hy.lt hw) (by omega : 0<q)
    have hj := Nat.mul_lt_mul_of_pos_left (he hx hy hl) (by omega : 0<q)
    rw [Nat.mul_left_comm q 10] at hj
    exact h.five_transfer (by omega) (by omega) (by omega)
      (hc _ (by omega) (Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul_left q hx.dvd) 5))
      (hc _ (by omega) (Nat.mul_dvd_mul_left 5 (Nat.mul_dvd_mul_left q hy.dvd)))
      (fits_big (by omega) (by omega))
  subst y
  apply h.joint_five_transfer (by omega) ht hc (hx.grow q)
  obtain ⟨r,hr,hrw⟩ := hv x hx
  rw [hrw,Nat.mul_left_comm q r]
  exact fits_product (by omega) hr

theorem Peak.tail_five (h : Peak 2 q (5*w)) (ho : ¬2∣(5*w)) (ht : ¬3∣q*w)
    (hb : Q 2 (5*w)≤b) (hd : 1<d) (hh : 4*d≤q) (hs : 20≤q) (hg : b*b<Q 2 d)
    (ha : b*a w<Q 2 d) (hf : b*Q 5 w*b^3<Q 2 d) (hk : w<5^(k+1))
    (hm : a (q*(5*w))≤c*modulus (q*(5*w))) : Q 2 d≤c*Q 5 w*(b^3)^k := by
  have hz := h.base
  have hw : 0<w := by omega
  have := Nat.le_mul_of_pos_right q hw
  have hb' := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hb
  obtain ⟨he,hc,_,hz⟩ := h.tail_setup ho hb hd hh hg
  obtain ⟨hi,hu⟩ := he.tail_five h.pair.right ho ht hc hz hd hh hs hg ha hf
  rw [Nat.mul_left_comm q 5] at hm
  exact he.tail_cost (by omega) fivePrime h.pair.right (by omega)
    (by decide) hw hk hi (Nat.pow_pos hb') hu hd hh hm

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_five
#print axioms A211384Rounding.Peak.tail_five
