import A211384Track22FixFive

/-!
# A uniform doubling bound forces a contradiction near three times a prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem fix_close_cost (hd : 0<d) (hg : d^5≤b^2*u) (hh : u≤b*(b*(v*w)))
    (hv : v≤b^2*d^2) (hw : w≤b^2*d^2) : d≤b^8 := by
  have hi := Nat.le_trans hg (Nat.mul_le_mul_left _
    (Nat.le_trans hh (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hv hw)))))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hd (n:=4))
  rw [←Nat.pow_succ']
  apply Nat.le_trans hi
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add,←Nat.pow_add,←Nat.mul_assoc b b,
    ←Nat.pow_two b,←Nat.mul_assoc,←Nat.pow_add,←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.le_refl _

theorem Prior.fix_eleven_close (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hh : 22000≤q) (hl : q<r) (hs : 11*q≤4*r) (ht : r≤4*q)
    (hn : 2*(11*(q*r))<n) (hc : Q 2 (11*(q*r))≤b)
    (hm : a (11*(q*r))≤b*modulus (11*(q*r))) : Q 3 q≤b^9 := by
  obtain ⟨h₁,h₂,h₃,_⟩ := odd_grid_low h elevenPrime hq hr (by decide) (by omega) hl hn hc
  have hi := Nat.mul_le_mul_right r hh
  have hx := Nat.le_trans (h.scale twoPrime (by omega : 1<q*r)
    (by decide : 0<11) (.inr (by decide)) hn) hc
  let d := max (Q 2 (2*q)) (max (Q 2 (2*r)) (Q 2 (22*q)))
  have ha : Q 2 (2*q)≤d := Nat.le_max_left ..
  have hb : Q 2 (2*r)≤d := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have hyd : Q 2 (22*q)≤d := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have h₄ := Nat.mul_le_mul_left q (by omega : 22000≤r)
  have he (v : Nat) (hv : 1<v) (hw : 1000*v≤q*r) : Q 2 v^5≤b^2*Q 22 (q*r) :=
    h.fix_gain_five hv hw (by omega) hx
  have h₅ : d^5≤b^2*Q 22 (q*r) := by
    unfold d
    suffices ∀ v, v=2*q ∨ v=2*r ∨ v=22*q → 1000*v≤q*r → Q 2 v^5≤b^2*Q 22 (q*r) by
      rcases Nat.le_total (Q 2 (2*q)) (max (Q 2 (2*r)) (Q 2 (22*q))) with h|h
      · rw [Nat.max_eq_right h]
        rcases Nat.le_total (Q 2 (2*r)) (Q 2 (22*q)) with h|h
        · rw [Nat.max_eq_right h]
          exact this _ (.inr (.inr rfl)) (by omega)
        rw [Nat.max_eq_left h]
        exact this _ (.inr (.inl rfl)) (by omega)
      rw [Nat.max_eq_left h]
      exact this _ (.inl rfl) (by omega)
    exact fun v hv => he v (by omega)
  have h₆ : Q 22 (q*r)≤b*(b*(Q 11 q*Q 11 r)) := by
    rw [show 22=2*11 by decide,q_mul (by decide) (by omega : 0<q*r)]
    exact Nat.mul_le_mul hc (three_upper elevenPrime hq hr hm)
  have h₇ := fix_short_chain hq.large ht hs h₁ h₂ ha hb
  have h₈ : Q 11 r≤b^2*d^2 := by
    have hu := low_chain (by omega) (by omega : 2*r≤2*r) (by omega : 11*q≤2*(2*r)) h₂ hb
    have hv := low_chain (by omega) (by omega : 22*q≤2*(11*q)) (by omega : 11*r≤2*(22*q)) h₃ hyd
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<r))
    rw [quot]
    apply Nat.le_trans (Nat.le_trans hv (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)))
    rw [Nat.pow_two,Nat.pow_two]
    exact Nat.le_of_eq (by ac_rfl)
  have hp := q_pos (by decide : 0<2) (by omega : 0<2*q)
  have hd := fix_close_cost (Nat.lt_of_lt_of_le hp ha) h₅ h₆ h₇ h₈
  have hu := low_chain (by omega) (by omega : 2*q≤2*q)
    (by omega : 3*q≤2*(2*q)) h₁ (Nat.le_trans ha hd)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  rw [quot,Nat.pow_succ b 8,Nat.mul_assoc]
  exact hu

end A211384Rounding
#print axioms A211384Rounding.fix_close_cost
#print axioms A211384Rounding.Prior.fix_eleven_close
