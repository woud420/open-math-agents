import A211384Track22FiniteTieTotientDensity

/-!
# Descent from a linear power bound at deep greedy sources
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_totient_descent (h : Peak p q (r*x)) (hz : 27≤r*x) (hc : ¬Nat.Prime (r*x))
    (hr : TieLeast r (r*x)) (hx : 1<x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (ht : (tieOffset r (k+1) (t+1))^((k+2)*(k+1))<x)
    (hl : ¬TieTotientSurge r x (r*x-1) t k) :
    FailedComposite p q (r*x) ∧ Earlier (p*q*(r*x)) := by
  have hr' := hr.1.large
  have hu := Nat.mul_le_mul_right x hr'
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos
    (by have := h.pair.left.large;omega : 0<p) (by have := h.pair.right.large;omega : 0<q))
  apply h.test_descent (by omega) hc
  intro hf
  have hm := h.modulus_square_high hz hs hf hh
  rw [Nat.pow_two] at hm
  obtain ⟨i,hi⟩ := (h.before.tie_totient_spike hr.1 hx (h.high_slot (by omega) hs hf hh).2.1
    (by omega) (by omega) (by omega) hm t k)
  exact hl (hi.surge hr' hx ht)

theorem Peak.tie_totient_linear (h : Peak p q (r*x)) (hz : 27≤r*x) (hc : ¬Nat.Prime (r*x))
    (hr : TieLeast r (r*x)) (hx : 1<x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (ht : (tieOffset r (k+1) (t+1))^((k+2)*(k+1))<x)
    (hy : 0<y) (he : y*(t+1)*(x-x.totient)≤b*t*x.totient)
    (hl : ∀ i, 0< i → i<x → i∣x → x^k< i^(k+1) → (x/i)^(k+1)<x →
      Nat.gcd (multiplier (r*i)) (K r x)^(b*(x/i))≤a (r*x-1)^y) :
    FailedComposite p q (r*x) ∧ Earlier (p*q*(r*x)) := by
  apply h.tie_totient_descent hz hc hr hx hs hh ht
  intro ht'
  obtain ⟨i,e,hi,hv,hd,h₁,h₂,h₃,h₄,h₅⟩ := ht'.linear hx hy he
  have hr' := hr.1.large
  have hm := mul_pos_of_step (Nat.mul_pos (by omega : 0<r) hi)
  have hh' := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd h₃ h₄)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_left hh' _)
    (hl _ hi hv hd h₁ h₂)) h₅

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_totient_descent
#print axioms A211384Rounding.Peak.tie_totient_linear
