import A211384Track22FiniteFourthCharge

/-!
# Three support bounds allowing small prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.root_shift (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 3≤p) (he : RungEarly p z k b) (hb : 0<b)
    (hv : 2≤u) (hx : a (z-1)^(u+1)<c*a z) (hm : c*b≤a (Nat.sqrt z)) :
    u*k+(u+1)<z.primeFactors.card := by
  have hw := Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left _
    (Nat.le_trans (h.interp_half (by omega) hp)
      (Nat.mul_le_mul h.loss.le (term_mono (show (z+1)/2≤z-1 by omega)))))
  rw [Nat.pow_succ,←Nat.mul_assoc] at hw
  exact h.root_linear hz hs hf hh hp he hb hv (Nat.lt_of_mul_lt_mul_right hw).le hx hm

theorem Peak.root_step (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 3≤p) (he : RungEarly p z k b) (hb : 0<b)
    (hv : 2≤u) (hd : a (z-1)^(u+1)≤c^2*Q p z)
    (hx : a (z-1)^(u+1)<c*a z) (hm : c*b≤a (Nat.sqrt z)) :
    (u+1)*k+(u+1)<z.primeFactors.card := by
  have hy := step_base_size (by omega : 26≤z)
  have hc := h.root_shift hz hs hf hh hp he hb hv hx hm
  have ht := Nat.mul_le_mul_right k hv
  exact root_increment (by omega : 1<a (z-1)) (positive (Nat.sqrt_pos.mpr (by omega))) hb
    (h.root_paid hz hs hf hh hp he hb) hd hx hm (by omega) (by decide)

theorem Peak.root_conditions (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 3≤p) (he : RungEarly p z k d) (hd : 0<d) :
    (p=q → 36*d≤a (Nat.sqrt z) → 2*k+3<z.primeFactors.card) ∧
    (3*multiplier (p*q*z)*d≤a (Nat.sqrt z) → 3*k+3<z.primeFactors.card) ∧
    (Q p z*a (z-1)<b*Q p (z-1) → Q q z*a (z-1)<c*Q q (z-1) →
      3*multiplier (p*q*z)*(b*c)*d≤a (Nat.sqrt z) → 4*k+4<z.primeFactors.card) := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl hm
    have hc := h.equal_cube hz hs hf hh
    rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hc
    exact h.root_shift hz hs hf hh hp he hd (by decide : 2≤2) hc hm
  · intro hm
    have ht := (h.rung_product hz hs hf hh hp).2.1
    rw [show 9=3^2 by decide,←Nat.mul_pow] at ht
    exact h.root_step hz hs hf hh hp he hd (by decide : 2≤2) ht.le (h.rung_grow hz hs hf hh) hm
  intro hl hr hm
  have hx := h.fourth_two hz hh hl hr
  have ht := (h.fourth_slot hz hp hh hx).2.1
  have hb : 0<b*c := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hx))
  apply h.root_step hz hs hf hh hp he hd (by decide : 2≤3) _ hx hm
  rw [Nat.mul_pow,Nat.mul_pow,show 3^2=9 by decide]
  exact le_trans ht.le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_pow (by decide))))

end A211384Rounding
#print axioms A211384Rounding.Peak.root_shift
#print axioms A211384Rounding.Peak.root_step
#print axioms A211384Rounding.Peak.root_conditions
