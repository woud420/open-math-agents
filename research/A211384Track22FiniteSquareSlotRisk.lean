import A211384Track22FiniteSquareSlotExact

/-!
# Exact cost or a near-halving at arbitrary support

At least one of the two alternatives is necessary at every passing peak.
The parameter y may be Y−1 without a hypothesis, or Y if the previous
row is paid.
-/
namespace A211384Rounding

variable {p q z y : ℕ}

def SlotRisk (p q z y : ℕ) :=
  (slots p q z=1 ∧ multiplier (p*q*z)=1 ∧ 2*T p q z*y<G p q z*(a (z-1)+2)) ∨
  16*T p q z^2*y<G p q z*H p q z*a z

theorem SlotRisk.swap (h : SlotRisk q p z y) : SlotRisk p q z y := by
  unfold SlotRisk at *
  rw [slots_swap] at h
  unfold T C H L G at *
  rwa [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z))] at h

theorem Peak.risk_left (h : Peak p q z) (hz : 27≤z)
    (hs : ridgeBound (a (p*z-1)) (a (q*z-1)) (K p z) (K q z)
      ((test p q z).first (a (z-1)+2)) (T p q z) ((test p q z).left))
    (hf : (test p q z).fits (a (z-1)+2))
    (hy : 0<y) (hlp : previousRow p q z*y≤a (p*z-1)*a (q*z-1)) : SlotRisk p q z y := by
  have hc := h.crossing (by omega)
  have hb : 0<a (z-1)+2 := by omega
  have hp := pitch_pos hc.hp (by omega : 0<z)
  obtain ⟨hl,hr,_⟩ := hc.ridge_reset hb (.inl hs) hf
  have hg : G p q z∣K p z := by rw [←reset_quotient hl];exact Nat.gcd_dvd_left ..
  let U := (test p q z).first (a (z-1)+2)
  have hx : a (p*z-1)<U*(a (z-1)+2) := step_side_above hp hb hg
  rcases Nat.lt_or_ge U (2*K p z) with ht|hu
  · have he := (h.step_first (by omega) (.inl hs) hf ht).1
    have hm := hc.slots_ge
    have hm' := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (by have := hc.hp;omega : 0<p)
      (by have := hc.hq;omega : 0<q)) (by omega : 0<z))
    refine .inl ⟨he,by omega,?_⟩
    have hu : a (p*z-1)<K p z*(a (z-1)+2) := by
      rcases ridge_small ht with hh|hh
      · change U = 0 at hh
        rw [hh,Nat.zero_mul] at hx
        omega
      change U = K p z at hh
      rwa [hh] at hx
    have he' := Nat.mul_lt_mul_of_pos_right (hc.edge hb (.inl hs) hf)
      hy
    rw [reset_quotient hl] at he'
    have hh := Nat.mul_le_mul_left (G p q z) (Nat.le_trans hlp
      (Nat.mul_le_mul_right _ (Nat.le_of_lt hu)))
    apply Nat.lt_of_mul_lt_mul_right (a:=K p z*a (q*z-1))
    linarith
  right
  have ha : T p q z*ridgePrice (a (p*z-1)) (a (q*z-1)) (K p z) (K q z) U <
      G p q z*previousRow p q z*(U-K p z) := hs.2.1 hu
  have ht : previousRow p q z≤Q p (q*z)*K q z*a z := by
    rw [←reset_quotient hr,Nat.mul_assoc (Q p (q*z)),quot,quot,←Nat.mul_assoc p q]
    exact hc.previous_bound
  rw [Nat.mul_assoc (G ..)] at ha
  have h₁ := exact_slot_cancel hlp (positive (by
    have := lt_index hc.hp (by omega : 0<z);omega : 0<p*z-1)) ha ht
  have hk : K p z=G p q z*deleted p q z := by
    rw [←reset_quotient hl,Nat.mul_comm,G,deleted,residual_mul]
  exact slot_square_ratio hu (by have := hc.joint_half;have := hc.gpos;omega) hp hk
    (delete_quot hc.hp hc.hq (by omega)).symm h₁

theorem Peak.risk (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hy : 0<y) (hl : previousRow p q z*y≤a (p*z-1)*a (q*z-1)) : SlotRisk p q z y := by
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  rcases hs with hs|hs
  · exact h.risk_left hz hs hf hy hl
  refine SlotRisk.swap (h.symm.risk_left hz ?_ ((h.symm.crossing (by omega)).reset h₂ h₁
    (by omega)) hy (by unfold previousRow at *;rwa [Nat.mul_comm q p,Nat.mul_comm (Q q (z-1)),
      Nat.mul_comm (a (q*z-1))]))
  simp only [Test.second,Test.first,test,T,G,C,L] at hs ⊢
  rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
    Nat.mul_comm (Q q (z-1))]
  exact hs

theorem Peak.all_risk (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) : SlotRisk p q z (a (z-1)-1) := by
  have hy := step_base_size (by omega : 26≤z)
  apply h.risk hz hs hf (by omega)
  have h₀ : (a (z-1)+1)*(a (z-1)-1)≤a (z-1)*a (z-1) :=
    by rw [Nat.mul_sub,Nat.add_mul,Nat.mul_one,Nat.one_mul];omega
  refine Nat.le_trans (Nat.mul_le_mul_right _ (h.row_area hz hs hf)) ?_
  rw [Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left _ h₀) ?_
  rw [Nat.mul_mul_mul_comm,quot,quot]
  exact Nat.mul_le_mul (term_mono (prev_index h.pair.left.large h.base))
    (term_mono (prev_index h.pair.right.large h.base))

end A211384Rounding
#print axioms A211384Rounding.Peak.risk
#print axioms A211384Rounding.Peak.all_risk
