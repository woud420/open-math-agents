import A211384Track22FiniteReturnSilentExtra
import A211384Track22FiniteReturnSilentRightTrace

/-!
# An earlier parity loss entirely within qz
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnRightLoss (q z : Nat) :=
  ∃ r s i, r∈z.primeFactors ∧ r≠q ∧ IsPrime s ∧ (r≠2 ∨ s≠2) ∧ 1< i ∧ r*s*i∣q*z ∧
    2∣Q r i ∧ ¬2∣Q r (s*i) ∧ 2∣lossDiv r s i ∧
    Q r i<Q r (s*i) ∧ Q r i≤lossDiv r s i*(Q r (s*i)-Q r i) ∧
    ¬2∣Q r (q*(z/r))

theorem Peak.return_right_loss (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (ho : 2∣z) (hx : ReturnEvenShape z)
    (ht : ∀ r∈z.primeFactors, r≠q → r<181) :
    ReturnRightLoss q z := by
  obtain ⟨r,hr,hne,ha⟩ := h.return_right_source hz hb hs hf he
  have hp := (Nat.mem_primeFactors.mp hr).1
  have hq := h.pair.right.large
  have hu := odd_prime_not_even h.pair.right (by have := h.pair.odd;omega)
  have hh : ¬ JointSilent 2 (q*z) r := fun hh=>
    Nat.not_le_of_gt (ht r hr hne) (return_silent_extra hr hh ho hu hx)
  obtain ⟨s,i,hp',hne',hi,hd,h₁,h₂⟩ := return_right_trace hr (by omega) hh ha
  have hv := Nat.mul_pos (by omega : 0<q) (by omega : 0<z)
  have h₃ := Nat.le_of_dvd hv hd
  have h₄ := h.before r s i ⟨prime_iff.mpr hp,hp',hne'⟩ hi
    (by rw [Nat.mul_assoc 2 q]; omega)
  have h₅ := return_parity_loss hp.pos hi h₁ h₂
  have hw := origin_rise_strict hp.pos (by omega) h₄ (by decide : 1<2) h₅
  exact ⟨r,s,i,hr,hne,hp',hne',hi,hd,h₁,h₂,h₅,hw.1,hw.2,ha⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.return_right_loss
