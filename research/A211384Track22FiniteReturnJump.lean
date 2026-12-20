import A211384Track22FiniteReturnPaid
import A211384Track22HalvingLarge

/-!
# An eightfold jump once the pair term and the larger quotient are covered
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_risk_left (h : Peak p q z) (hz : 27≤z)
    (hs : ridgeBound (a (p*z-1)) (a (q*z-1)) (K p z) (K q z)
      ((test p q z).first (a (z-1)+2)) (T p q z) ((test p q z).left))
    (hf : (test p q z).fits (a (z-1)+2))
    (hlp : previousRow p q z*y≤a (p*z-1)*a (q*z-1))
    (hu : 2*K p z ≤ (test p q z).first (a (z-1)+2)) :
    8*y<a z := by
  have hc := h.crossing (by omega)
  have hb : 0<a (z-1)+2 := by omega
  have hp := pitch_pos hc.hp (by omega : 0<z)
  obtain ⟨hl,hr,_⟩ := hc.ridge_reset hb (.inl hs) hf
  let U := (test p q z).first (a (z-1)+2)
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
  have hh := slot_square_ratio hu (by have := hc.joint_half;have := hc.gpos;omega) hp hk
    (delete_quot hc.hp hc.hq (by omega)).symm h₁
  apply Nat.lt_of_mul_lt_mul_left (a:=2*T p q z^2)
  have := Nat.mul_le_mul_right (a z) (Nat.mul_le_mul hc.joint_half
    (top_bound hc.hp hc.hq hc.hz hc.drop))
  linarith

theorem Peak.return_jump (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hl : RowPaid p q z) (ht : BothLarge p q z) : 8*a (z-1)<a z := by
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  rcases hs with hs|hs
  · exact h.return_risk_left hz hs hf hl ht.1
  refine h.symm.return_risk_left hz ?_ ((h.symm.crossing (by omega)).reset h₂ h₁
    (by omega)) hl.swap ?_
  · simp only [Test.second,Test.first,test,T,G,C,L] at hs ⊢
    rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
      Nat.mul_comm (Q q (z-1))]
    exact hs
  have hv := ht.2
  simp only [Test.first,Test.second,test,G] at hv ⊢
  rwa [Nat.gcd_comm]

theorem Peak.return_pair (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hi : p≤q) (hu : a (p*q)≤Q p z) (hy : 2*Q q z≤a (z-1)) : 8*a (z-1)<a z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have ht := quotient_spacing (by omega : 0<z) (by omega : 0<p) hi
  obtain ⟨hr,_,hl⟩ := h.return_strict hz (by omega) hs hf (by omega)
  have hw := (h.crossing (by omega)).strict_previous (by omega) hs hf
    (Nat.le_trans hu (Nat.le_mul_of_pos_right _ (by omega : 0<q-1)))
  exact h.return_jump hz hs hf hl (h.both_large (by omega) hs hf hi hy hw.1 hr)

end A211384Rounding
#print axioms A211384Rounding.Peak.return_risk_left
#print axioms A211384Rounding.Peak.return_jump
#print axioms A211384Rounding.Peak.return_pair
