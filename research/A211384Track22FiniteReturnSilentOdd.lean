import A211384Track22FiniteReturnSilentChain

/-!
# An actual earlier even-to-odd quotient rise already inside the short side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnOddLoss (z : Nat) :=
  ∃ r s i, r∈z.primeFactors ∧ r≠2 ∧ IsPrime s ∧ 1< i ∧ r*s*i∣2*z ∧
    2∣Q r i ∧ ¬2∣Q r (s*i) ∧ 2∣lossDiv r s i ∧
    Q r i<Q r (s*i) ∧ Q r i≤lossDiv r s i*(Q r (s*i)-Q r i) ∧
    ¬2∣Q r (2*(z/r))

theorem Peak.return_odd_loss (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (ho : 2∣z)
    (ht : (3∣z ∧ ∀ r∈z.primeFactors,r<181) ∨
          (¬5∣z ∧ ∀ r∈z.primeFactors,r<53) ∨
          (∀ r∈z.primeFactors, r<167 ∧ r≠5 ∧ r≠53 ∧ r≠61 ∧ r≠103)) :
    ReturnOddLoss z := by
  obtain ⟨r,hr,hne,ha⟩ := h.return_odd_source hz hb hs hf he
  have hx := return_silent_seed hr hne ho (by
    rcases ht with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|h₁
    · exact .inl ⟨h₁,h₂ r hr⟩
    · exact .inr (.inl ⟨h₁,h₂ r hr⟩)
    exact .inr (.inr (h₁ r hr)))
  obtain ⟨x,hl,_,hd,h₂⟩ := hx
  obtain ⟨hp,hd',_⟩ := Nat.mem_primeFactors.mp hr
  have hm : r*(2*(z/r))=2*z := by rw [Nat.mul_left_comm,Nat.mul_div_cancel' hd']
  have hv := Nat.pos_of_mul_pos_left (by omega : 0<r*(2*(z/r)))
  obtain ⟨s,i,hs',hi,h₁,h₃,h₄⟩ := return_parity_drop hl h₂ hd ha hv
  have h₅ : r*s*i∣2*z := by rw [←hm,Nat.mul_assoc];exact Nat.mul_dvd_mul_left _ h₁
  have h₆ := Nat.le_of_dvd (by omega : 0<2*z) h₅
  have h₇ := lt_index h.pair.right.large (by omega : 0<2*z)
  rw [Nat.mul_left_comm q,←Nat.mul_assoc] at h₇
  have hu := h.before r s i ⟨prime_iff.mpr hp,hs',.inl hne⟩ hi (by omega)
  have hv := return_parity_loss hp.pos hi h₃ h₄
  have hw := origin_rise_strict hp.pos (by omega) hu (by decide : 1<2) hv
  exact ⟨r,s,i,hr,hne,hs',hi,h₅,h₃,h₄,hv,hw.1,hw.2,ha⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.return_odd_loss
