import A211384Track22FiniteReturnFreeze

/-!
# Slot and jump bounds at frozen prime-power quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 180000000 in
theorem return_70 : a 70=6825 := by
  rw [←pscompute_get pack_certificate.1 (by decide : 70<2869)]
  decide +kernel

theorem Peak.return_frozen_descent (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hu : hasPower (Q p z))
    (hl : ∀ r∈z.primeFactors, r≠p → z<70*r) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent hz hc
  intro hf
  obtain ⟨r,x,hr,hn,hx,hh,_⟩ := h.return_frozen hz hc hs hf hu
  have hd : r∣z := ⟨x,hh⟩
  have hv := hl r (Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,hd,by omega⟩) hn
  rw [hh,Nat.mul_comm 70] at hv
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_left r hx) hv

theorem Widest.return_frozen_descent (hw : Widest p q z) (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hi : p≤q) (hu : hasPower (Q p z))
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : z<70*q ∨ a (z-1)<6825*(slots p q z+1) ∨
      (a z≤8*(a (z-1)+6823) ∧ Q p z≠2*Q p (q*z))) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨hl,hv⟩ := hw.return_frozen h (by omega) hc hi hu hs hf
  rw [return_70] at hv
  rcases hh with hh|hh|⟨hh,hn⟩
  · omega
  · have := Nat.le_trans (slot_gcd h).1 (slot_gcd h).2
    omega
  have := Nat.div_le_self (Q p z) (Nat.gcd (Q p z) (Q p (q*z)))
  have := q_pos (p:=p) (z:=z) (by have := h.pair.left.large;omega) (by omega)
  have := h.return_margin hz hs hf hn (b:=6824) (by unfold lossDiv residual;omega) (by decide)
  omega

end A211384Rounding
#print axioms A211384Rounding.return_70
#print axioms A211384Rounding.Peak.return_frozen_descent
#print axioms A211384Rounding.Widest.return_frozen_descent
