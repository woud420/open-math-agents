import A211384Track22FiniteEndThirdPairs

/-!
# Local rounding descent with arbitrary base support
-/
namespace A211384Rounding

variable {q z r s t x y b c i d : Nat}

def lowerCharges (q r s x : Nat) :=
  ∏ d ∈ (Nat.divisors x).erase x, multiplier (r*(s*d))*multiplier (q*(r*(s*d)))

theorem lowerCharges_pos (hq : 1<q) (hr : 1<r) (hs : 1<s) (hx : 0<x) :
    0<lowerCharges q r s x := by
  apply Finset.prod_pos
  intro d hd
  have hh := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1 hx
  have hu := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hh)
  exact Nat.mul_pos (mul_pos_of_step hu) (mul_pos_of_step (Nat.mul_pos (by omega) hu))

theorem lowerCharges_prime (ht : IsPrime t) :
    lowerCharges q r s t=multiplier (r*s)*multiplier (q*(r*s)) := by
  have hi := ht.large
  have he : (Nat.divisors t).erase t={1} := by
    ext d
    simp only [Finset.mem_erase,Nat.mem_divisors,Finset.mem_singleton]
    constructor
    · exact fun hd => (ht.factors d hd.2.1).resolve_right hd.1
    intro hd
    subst d
    exact ⟨by omega,Nat.one_dvd _,by omega⟩
  rw [lowerCharges,he,Finset.prod_singleton,Nat.mul_one]

theorem Peak.end_pair_required (h : Peak 2 q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hj : JumpThree 2 q (r*(s*x))) :
    H r s (q*x)∣lowerCharges q r s x := by
  have hq := h.pair.right
  have hi := Nat.lt_of_lt_of_le hs.large (Nat.le_mul_of_pos_right _ hx)
  have hl := lt_index hr.large (by omega : 0<s*x)
  have hv := lt_index hq.large (by omega : 0<r*(s*x))
  exact end_pair_shifted_reset hq hr hs hx (reset_large (by omega) hj.1)
    (reset_large (by omega) hj.2.2.1)

theorem Peak.earlier_pair (h : Peak 2 q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hi : 26 ≤ i) (hl : i ≤ r*(s*x)) (hp : ¬Nat.Prime i)
    (hd : d ∣ a i) (hw : (test 2 q (r*(s*x))).oneSided (proposal a i d (r*(s*x))))
    (hn : ¬H r s (q*x)∣lowerCharges q r s x) :
    FailedComposite 2 q (r*(s*x)) ∧ Earlier (2*q*(r*(s*x))) :=
  h.step_earlier hi hl hp hd hw fun hj => hn (h.end_pair_required hr hs hx hj)

theorem Peak.earlier_lower_charges (h : Peak 2 q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hi : 26 ≤ i) (hl : i ≤ r*(s*x)) (hp : ¬Nat.Prime i)
    (hd : d ∣ a i) (hw : (test 2 q (r*(s*x))).oneSided (proposal a i d (r*(s*x))))
    (hg : lowerCharges q r s x*Q r (q*x)<Q r (s*(q*x))) :
    FailedComposite 2 q (r*(s*x)) ∧ Earlier (2*q*(r*(s*x))) := by
  apply h.earlier_pair hr hs hx hi hl hp hd hw
  intro he
  have hq := h.pair.right.large
  have hr' := hr.large
  have hv := Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ hx)
  have ha := end_third_gain hr' hs.large hv hg
  have hh := Nat.le_of_dvd (lowerCharges_pos hq hr' hs.large hx) he
  have ht : 0<G r s (q*x) := Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega))
  exact Nat.not_lt_of_ge (Nat.le_trans hh (Nat.le_mul_of_pos_right _ ht)) ha

theorem Peak.earlier_price (h : Peak 2 q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hu : r≠s) (hx : 0<x) (hi : 26 ≤ i) (hl : i ≤ r*(s*x)) (hp : ¬Nat.Prime i)
    (hd : d ∣ a i) (hw : (test 2 q (r*(s*x))).oneSided (proposal a i d (r*(s*x))))
    (hb : Q 2 (q*(r*(s*x)))≤b)
    (hh : EndHigh (q*x) (q*(r*(s*x))) (max r s) (b*lowerCharges q r s x)) :
    FailedComposite 2 q (r*(s*x)) ∧ Earlier (2*q*(r*(s*x))) := by
  have hn := h.before
  rw [Nat.mul_assoc] at hn
  rw [Nat.mul_left_comm q r,Nat.mul_left_comm q s] at hn hb hh
  have hq := h.pair.right.large
  exact h.earlier_lower_charges hr hs hx hi hl hp hd hw
    (end_relative_local hn hr hs hu (Nat.mul_pos (by omega) hx) hb hh)

end A211384Rounding
#print axioms A211384Rounding.lowerCharges_pos
#print axioms A211384Rounding.lowerCharges_prime
#print axioms A211384Rounding.Peak.end_pair_required
#print axioms A211384Rounding.Peak.earlier_pair
#print axioms A211384Rounding.Peak.earlier_lower_charges
#print axioms A211384Rounding.Peak.earlier_price
