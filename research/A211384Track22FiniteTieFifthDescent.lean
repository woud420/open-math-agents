import A211384Track22FiniteTieFifthSpike

/-!
# Descent whenever no deep multiplier supplies a seven fifths surge
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieFifthSurge (p x v k : Nat) :=
  ∃ i e, 0< i ∧ i<x ∧ i∣x ∧ x^k< i^(k+1) ∧ (x/i)^(k+1)<x ∧
    e∣multiplier (p*i) ∧ e∣K p x ∧ (a v).log2^5<(e.log2+1)^5*(x/i)^7

theorem Peak.tie_fifth_descent (h : Peak p q (r*x)) (hz : 27≤r*x) (hc : ¬Nat.Prime (r*x))
    (hr : TieLeast r (r*x)) (hx : 1<x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (ht : (tieOffset r (k+1) 25)^((k+2)*(k+1))<x)
    (hl : ¬TieFifthSurge r x (r*x-1) k) :
    FailedComposite p q (r*x) ∧ Earlier (p*q*(r*x)) := by
  have hr' := hr.1.large
  have hu := Nat.mul_le_mul_right x hr'
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos
    (by have := h.pair.left.large;omega : 0<p) (by have := h.pair.right.large;omega : 0<q))
  apply h.test_descent (by omega) hc
  intro hf
  have hm := h.modulus_square_high hz hs hf hh
  rw [Nat.pow_two] at hm
  obtain ⟨i,hi⟩ := (h.before.tie_fifth_spike hr hx (h.high_slot (by omega) hs hf hh).2.1
    (by omega) (by omega) (by omega) hm k)
  obtain ⟨hi,hv,hd,h₁,h₂,e,he⟩ := hi.factor hr' hx ht
  exact hl ⟨i,e,hi,hv,hd,h₁,h₂,he⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_fifth_descent
