import A211384Track22FiniteEndThirdCharge

/-!
# Rounding descent at a binary peak with at most two distinct base primes
-/
namespace A211384Rounding

variable {q z r s x b i d : Nat}

/-- A binary peak that evades descent would have an inexpensive pair of deletions. -/
theorem Peak.end_two_cost (h : Peak 2 q z) (hz : 3≤z) (hc : ¬ThreeDistinct z)
    (hb : Q 2 (q*z)≤b) (hj : JumpThree 2 q z) :
    ∃ r s x, IsPrime r ∧ IsPrime s ∧ r<s ∧ 1<x ∧ z=r*(s*x) ∧ EndCost r s (q*x) b := by
  have hq := h.pair.right
  have hi := hq.large
  have ht := lt_index hi (by omega : 0<z)
  have hm := reset_large (by omega : 3≤q*z) hj.2.2.1
  have hh := h.before
  rw [Nat.mul_assoc] at hh
  obtain ⟨r,s,x,hr,hs,hl,hx,rfl,_⟩ := hh.step_tie hz (by omega) hj.1 hc
  refine ⟨r,s,x,hr,hs,hl,hx,rfl,?_⟩
  have hm' : multiplier (r*(s*x))=1 := by
    rw [multiplier,reset_large hz hj.1,Nat.div_self (modulus_pos _)]
  apply Classical.byContradiction
  intro hn
  rw [Nat.mul_left_comm q r,Nat.mul_left_comm q s] at hb
  have he := end_relative_of_no_cost (c:=1) hb (by rwa [Nat.mul_one])
  have hv := end_third_price hq hr hs hl (by omega : 0<x) hc hm he
  have hr' := hr.large
  have hg : 0<G r s (q*x) := Nat.gcd_pos_of_pos_left _
    (q_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
  omega

theorem Peak.earlier_two_base_local (h : Peak 2 q z) (hc : ¬ThreeDistinct z)
    (hb : Q 2 (q*z)≤b) (hi : 26 ≤ i) (hl : i ≤ z) (hp : ¬Nat.Prime i)
    (hd : d ∣ a i) (hs : (test 2 q z).oneSided (proposal a i d z))
    (hk : ∀ r s x, IsPrime r → IsPrime s → r<s → 1<x → z=r*(s*x) →
      EndHigh (q*x) (q*z) s b) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.step_earlier hi hl hp hd hs
  intro hj
  obtain ⟨r,s,x,hr,ht,hl',hx,hz,he⟩ := h.end_two_cost (by omega) hc hb hj
  have hh := hk r s x hr ht hl' hx hz
  have hn := h.before
  rw [Nat.mul_assoc] at hn
  rw [hz,Nat.mul_left_comm q r,Nat.mul_left_comm q s] at hn hh
  have hq := h.pair.right.large
  exact EndHigh.reject (by rwa [max_eq_right (Nat.le_of_lt hl')]) hn hr ht (by omega)
    (Nat.mul_pos (by omega) (by omega)) he

theorem earlier_two_base (b : Nat) :
    ∃ w, ∀ q z i d, Peak 2 q z → w≤q*z → Q 2 (q*z)≤b → ¬ThreeDistinct z →
      26 ≤ i → i ≤ z → ¬Nat.Prime i → d ∣ a i → (test 2 q z).oneSided (proposal a i d z) →
      FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  obtain ⟨w,hw⟩ := end_pair_all b
  refine ⟨w,?_⟩
  intro q z i d h hn hb hc hi hl hp hd hs
  apply h.step_earlier hi hl hp hd hs
  intro hj
  obtain ⟨r,s,x,hr,ht,hl',hx,hz,he⟩ := h.end_two_cost (by omega) hc hb hj
  have hh := h.before
  rw [Nat.mul_assoc] at hh
  rw [hz,Nat.mul_left_comm q r,Nat.mul_left_comm q s] at hn hh
  have hq := h.pair.right.large
  exact Nat.not_lt_of_ge hn (hw r s (q*x) hh hr ht (by omega)
    (Nat.mul_pos (by omega) (by omega)) he)

end A211384Rounding
#print axioms A211384Rounding.Peak.end_two_cost
#print axioms A211384Rounding.Peak.earlier_two_base_local
#print axioms A211384Rounding.earlier_two_base
