import A211384Track22FiniteRungGap

/-!
# Uniform descent at all gaps for polynomially bounded multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_gap_descent (h : Peak p q (r*x)) (hz : 27≤r*x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (hr : TieLeast r (r*x)) (hx : 1<x) (hk : 1<k)
    (he : RungGap r x k ∧ (¬RungPanel x (rungCut r k) (rungStretch r k) k ∨
      (3*multiplier (p*q*(r*x))≤a (Nat.sqrt x) ∧
       ¬RungPanel x (rungCut r k) (rungStretch r k) (2*k))) ∨
     RungThin r x k ∧ (3*multiplier (p*q*(r*x)))^2≤a (Nat.sqrt x) ∧
       ¬RungPanel x (rungCut r k) (rungStretch r k) k) :
    FailedComposite p q (r*x) ∧ Earlier (p*q*(r*x)) := by
  have hp := hr.1.large
  apply h.test_descent (by omega) (Nat.not_prime_mul (by omega) (by omega))
  intro hf
  rcases he with ⟨hg,he|⟨hm,he⟩⟩|⟨ht,hm,he⟩
  · exact he (h.rung_gap hz hs hf hh hr.1 hx hk hg).1
  · exact he ((h.rung_gap hz hs hf hh hr.1 hx hk hg).2 hm)
  exact he (h.rung_thin hz hs hf hh hr hx hk ht hm)

theorem rung_least_uniform (b d : Nat) :
    ∃ w, ∀ p q r x, Peak p q (r*x) → TieLeast r (r*x) → r≤x → w≤r*x →
      (test p q (r*x)).oneSided (a (r*x-1)+2) → (test p q (r*x)).fits (a (r*x-1)+2) →
      a (r*x-1)<2*(slots p q (r*x)+1) → multiplier (p*q*(r*x))≤b*(r*x)^d →
      ∀ k, 1<k →
        (RungGap r x k → RungPanel x (rungCut r k) (rungStretch r k) (2*k)) ∧
        (RungThin r x k → RungPanel x (rungCut r k) (rungStretch r k) k) := by
  obtain ⟨w,hw⟩ := slot_root_power (b^2) (2*d*2)
  refine ⟨w*w+27,?_⟩
  intro p q r x h hr ht hz hs hf hh hm k hk
  have hx := lt_of_lt_of_le hr.1.large ht
  have hl := Nat.mul_le_mul_right x ht
  have hg : w≤x := Nat.le_of_not_lt fun hu=>Nat.not_lt_of_ge (by omega : w*w≤x*x)
    (Nat.mul_lt_mul_of_lt_of_lt hu hu)
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  have hp := lt_index hr.1.large (by omega : 0<x)
  have hu := hw _ x h.before hg (by omega)
  rw [Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow] at hu
  rw [←Nat.pow_two] at hl
  have hi := Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl d))
  have hv := Nat.pow_le_pow_left hi 2
  have hh' : (3*multiplier (p*q*(r*x)))^2≤a (Nat.sqrt x) := by
    rw [Nat.mul_pow];omega
  have := Nat.le_self_pow (by decide : (2:Nat)≠0) (3*multiplier (p*q*(r*x)))
  exact ⟨fun he=>(h.rung_gap (by omega) hs hf hh hr.1 hx hk he).2 (by omega),
    fun he=>h.rung_thin (by omega) hs hf hh hr hx hk he hh'⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_gap_descent
#print axioms A211384Rounding.rung_least_uniform
