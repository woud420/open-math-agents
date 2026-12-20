import A211384Track22FiniteSpanLoad

/-!
# Every ordering of the prime deletions imposes an obstruction at high slot count
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

theorem Peak.span_load_high (h : Peak p q x) (hx : 26≤x)
    (hs : (test p q x).oneSided (a (x-1)+2))
    (hf : (test p q x).fits (a (x-1)+2))
    (hh : a (x-1)<2*(slots p q x+1))
    (hl : ∀ d, d∈l ↔ Removed p x d) :
    x≤spanLoad p l := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left x (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have hd : ∀ d∈l, 1<d := by
    intro d hd
    obtain ⟨r,hr,_,he⟩ := (hl d).mp hd
    have hv := Nat.pos_of_mul_pos_left (by omega : 0<r*d)
    by_contra! ht
    rw [show d=1 by omega,Nat.mul_one] at he
    rw [←he] at hr
    have := h.step_strict (by omega) (by omega) hs hf
    rw [prime_step hr (by omega)] at this
    have := positive (by omega : 0<x-1)
    omega
  have hm := (h.step_resets (by omega) (by omega) hs hf).2.1
  have hj := deletion_bound h.pair.left (by omega : 0<x) hl
    (by rw [Nat.one_mul];exact Nat.le_of_eq hm : a (p*x)≤1*modulus (p*x))
  rw [Nat.one_mul] at hj
  have ha := Nat.le_trans (slot_gcd h).1 (slot_gcd h).2
  by_contra! he
  have ht := Nat.le_trans (Nat.mul_le_mul_right (a 2) hj) (Nat.le_trans
    (h.before.span_load h.pair.left hd (by omega)) (term_mono (by omega : spanLoad p l≤x-1)))
  rw [show a 2=3 by decide,Nat.mul_comm _ 3] at ht
  omega

def spanWeight (p : Nat) : List Nat → Nat
  | [] => 2
  | d::l => p*(spanWeight p l+spanStride p*d)

theorem span_load_weight (hp : IsPrime p) (hd : ∀ d∈l, 1<d) :
    spanLoad p l≤spanWeight p l := by
  induction l with
  | nil => simp only [spanLoad,spanWeight,Nat.le_refl]
  | cons d l ih =>
    obtain ⟨hd,hl⟩ := List.forall_mem_cons.mp hd
    have hi := span_load_pos hp hl
    exact Nat.le_trans (Nat.le_of_lt (span_next hp (by omega : 0<d)
      (by omega : 0<spanLoad p l)).2) (Nat.mul_le_mul_left _ (Nat.add_le_add_right (ih hl) _))

theorem Peak.span_load_earlier (h : Peak p q x) (hx : 26≤x) (hc : ¬Nat.Prime x)
    (hs : (test p q x).oneSided (a (x-1)+2))
    (hh : a (x-1)<2*(slots p q x+1))
    (hl : ∀ d, d∈l ↔ Removed p x d) (hd : spanLoad p l<x) :
    FailedComposite p q x ∧ Earlier (p*q*x) :=
  h.test_descent hx hc fun hf=>Nat.not_lt_of_ge (h.span_load_high hx hs hf hh hl) hd

end A211384Rounding
#print axioms A211384Rounding.Peak.span_load_high
#print axioms A211384Rounding.span_load_weight
#print axioms A211384Rounding.Peak.span_load_earlier
