import A211384Track22FiniteJointLossMild11Descent

/-!
# One projected row beyond z when q exceeds twice the least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_mild_gap_wide {A Y W V K : Nat} (ha : 0<A)
    (hc : 17^5*(A*V)≤Y*Y^5*W) (hh : Y≤2*K)
    (hd : K*Y*(Y*W)<42*V) (he : Y^3≤2*A) : False := by
  have h₁ := Nat.mul_lt_mul_of_pos_left hd ha
  have h₂ := Nat.mul_lt_mul_of_pos_left h₁ (by decide : 0<4)
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul he hh) (le_refl (Y*(Y*W)))
  apply Nat.not_lt_of_ge hc
  exact lt_of_le_of_lt (le_trans (le_of_eq (by ring)) (le_trans h₃ (le_of_eq (by ring))))
    (lt_of_lt_of_le h₂ (le_trans (le_of_eq (show _=168*(A*V) by ring))
      (Nat.mul_le_mul_right _ (by decide))))

theorem Peak.joint_mild_gap_wide (h : Peak 2 q (p*x)) (hz : 27≤p*x)
    (hs : (test 2 q (p*x)).oneSided (a (p*x-1)+2)) (hf : (test 2 q (p*x)).fits (a (p*x-1)+2))
    (hh : a (p*x-1)<2*(slots 2 q (p*x)+1))
    (hd : Q 2 (p*x)*a (p*x-1)<6*Q 2 (p*x-1))
    (o : JointOrbit (p*x) p r s t u v) (hp : 2*p<q) (hr : q≤r) : False := by
  have hl := o.hl
  have hi := o.hs
  have hq := h.pair.right.large
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  obtain ⟨hm,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  have h₁ := h.modulus_square_high hz hs hf hh
  rw [←hm] at h₁
  have h₂ := o.mild11_upper h.before hx (Nat.le_mul_of_pos_left _ (by omega))
    (joint_orbit_factor o.fp).prime h.pair.right hm ha hb (.inr rfl) (by omega)
    (by omega) (.inl ⟨hr,rfl⟩)
  have hv := slot_gcd h
  have h₃ : a (p*x-1)≤2*Q 2 (p*x) := by omega
  let m := (q+1)/4*2-1
  have hm₁ : 0<m ∧ ¬2∣m ∧ 2*m<q ∧ q≤3*m := by unfold m;omega
  have h₄ : q*x≤m*(p*x-1) := by
    have h₅ := Nat.mul_le_mul_right x hl
    have h₆ := Nat.mul_le_mul_right x hm₁.2.2.2
    rw [Nat.mul_comm 3 m,Nat.mul_assoc] at h₆
    exact le_trans h₆ (Nat.mul_le_mul_left _ (by omega))
  have h₇ := h.joint_mild11_low hz hs hf hh hd hm₁.1 hm₁.2.1 hm₁.2.2.1
    (Nat.mul_le_mul_left (a (p*x-1)) (term_mono h₄))
  apply A211384Rounding.joint_mild_gap_wide (positive (by omega)) h₂ h₃ h₇
  rw [←quot,Nat.pow_succ,Nat.mul_comm (a (p*x-1)^2),←Nat.mul_assoc]
  exact Nat.mul_le_mul h₃ h₁.le

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild_gap_wide
