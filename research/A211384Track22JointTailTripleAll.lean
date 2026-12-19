import A211384Track22JointTailTriple

/-!
# Exponent twenty-three for every large prime divisor of an odd multiple of three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.tail_cap_three (h : Prior (2*(3*(q*w)))) (hq : IsPrime q)
    (ho : ¬2∣3*(q*w)) (hw : 0<w) (hc : JointLow b (3*(q*w)))
    (hd : 1<d) (hb : 3≤b) (hs : 120*d≤q) (ha : AtMostPrime q w)
    (hm : a (3*(q*w))≤b*modulus (3*(q*w))) : Q 2 d≤b^23 := by
  apply Nat.le_of_not_lt
  intro hg
  have hq' : 0<q := by omega
  have hv := Nat.le_mul_of_pos_right q hw
  have hk := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0<b) (by decide : 4≤23)) hg
  have he := h.tail_on_three hq ho hw hc hd hk hb hs
  have hu : TailSteps 3 q w (b^7) := by
    apply TailLinks.every hw
    intro t ht
    have hj := Nat.mul_dvd_mul_left 3 (Nat.mul_dvd_mul_left q ht)
    exact (h.tail_part hw ht).tail_on_three hq (fun hh => ho (Nat.dvd_trans hh hj))
      (Nat.pos_of_dvd_of_pos ht hw) (hc.part hj) hd hk hb hs
  have hl := Nat.lt_of_lt_of_le hg
    (h.tail_witness (by decide : 3≤3) hq' (by omega) hd (by omega))
  have hs' := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<b) (by decide : 21≤23))
    (Nat.le_of_lt hl)
  have ht : TailBridge 3 q w (b^7) := by
    by_cases hi : 5≤w
    · exact h.tail_three_bridge hq ho hi hc hd hk hb hs
    intro x hx hx'
    have he : 0<x := Nat.pos_of_mul_pos_left (by omega : 0<q*x)
    have hj := bounded_transfer (p:=3) hw (by omega : w≤4)
    have hh := Nat.pow_le_pow_left hb 3
    have hj' : a (3*4)≤3^3 := by decide +kernel
    have hi := Nat.le_trans hj (Nat.le_trans hj' hh)
    have hd' := Nat.mul_le_mul hi hi
    rw [←Nat.pow_add] at hd'
    exact Nat.le_trans (Nat.le_trans hd' (Nat.pow_le_pow_right (by omega) (by decide : 3+3≤7)))
      (Nat.le_mul_of_pos_right _ (q_pos (by decide) (Nat.mul_pos hq' he)))
  have hi := h.tail_sorted (by omega) threePrime hq (by omega) (by decide) hw
    (Nat.pow_pos (by omega)) he hu (by rw [←Nat.pow_mul];exact hs') ha ht hm
  rw [←Nat.pow_mul,←Nat.pow_two,←Nat.pow_add] at hi
  exact Nat.not_le_of_lt hl hi

theorem tail_largest (ht : 0<t) (hq : IsPrime q) (hd : q∣t) :
    ∃ r w, IsPrime r ∧ q≤r ∧ t=r*w ∧ AtMostPrime r w := by
  obtain ⟨r,⟨hr,w,he⟩,hh⟩ := largest_bounded (P:=fun r => IsPrime r ∧ r∣t)
    ⟨q,hq,hd⟩ (fun _ h => Nat.le_of_dvd ht h.2)
  exact ⟨r,w,hr,hh q ⟨hq,hd⟩,he,fun s hs hd' =>
    hh s ⟨hs,by rw [he];exact Nat.dvd_mul_left_of_dvd hd' _⟩⟩

theorem Prior.tail_all_three (h : Prior (2*(3*t))) (hq : IsPrime q) (ht : q∣t)
    (ho : ¬2∣3*t) (hc : JointLow b (3*t)) (hd : 1<d) (hb : 3≤b)
    (hs : 120*d≤q) (hm : a (3*t)≤b*modulus (3*t)) : Q 2 d≤b^23 := by
  obtain ⟨r,w,hr,hl,rfl,ha⟩ := tail_largest (by omega) hq ht
  have hw := Nat.pos_of_mul_pos_left (by omega : 0<r*w)
  exact h.tail_cap_three hr ho hw hc hd hb (by omega) ha hm

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_cap_three
#print axioms A211384Rounding.tail_largest
#print axioms A211384Rounding.Prior.tail_all_three
