import A211384Track22FiniteReturnSilentRightLoss

/-!
# Simultaneous losses on the two sides of a binary tie
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnSharedLoss (q z r : Nat) :=
  2∣lossDiv 2 q (z/r) ∧ Q 2 (z/r)<Q 2 (q*(z/r)) ∧ Q q (z/r)<Q q (2*(z/r))

theorem Peak.return_shared_loss (h : Peak 2 q z) (hr : r∈z.primeFactors)
    (hc : ¬Nat.Prime z) (hd : lossDiv 2 q z=2)
    (h₁ : ¬2∣Q r (2*(z/r))) (h₂ : ¬2∣Q r (q*(z/r))) :
    ReturnSharedLoss q z r := by
  obtain ⟨hp,hv,_⟩ := Nat.mem_primeFactors.mp hr
  have hh := Nat.mul_div_cancel' hv
  have hz := h.base
  have h₃ : 1<z/r := by
    by_contra! hn
    have h₄ := Nat.pos_of_mul_pos_left (by omega : 0<r*(z/r))
    rw [show z/r=1 by omega,Nat.mul_one] at hh
    exact hc (hh ▸ hp)
  have h' : Peak 2 q (r*(z/r)) := by rw [hh];exact h
  exact h'.carry (prime_iff.mpr hp) h₃ (by decide) (by rw [hh,hd])
    (Nat.prime_two.coprime_iff_not_dvd.mpr h₁) (Nat.prime_two.coprime_iff_not_dvd.mpr h₂)

def ReturnTwoLoss (q z : Nat) :=
  ∃ r s i t u j,
    r∈z.primeFactors ∧ r≠2 ∧ IsPrime s ∧ 1< i ∧ r*s*i∣2*z ∧
    2∣Q r i ∧ ¬2∣Q r (s*i) ∧ 2∣lossDiv r s i ∧ Q r i<Q r (s*i) ∧
    t∈z.primeFactors ∧ t≠q ∧ IsPrime u ∧ (t≠2 ∨ u≠2) ∧ 1< j ∧ t*u*j∣q*z ∧
    2∣Q t j ∧ ¬2∣Q t (u*j) ∧ 2∣lossDiv t u j ∧ Q t j<Q t (u*j) ∧
    (r=t → ReturnSharedLoss q z r)

theorem Peak.return_two_loss (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hu : 2∣z ∨ z^161≤q^41)
    (hx : ReturnEvenShape z)
    (ht : ∀ r∈z.primeFactors, r<181) (hh : ¬ReturnTwoLoss q z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  have hb : 0<a (z-1)+2 := by omega
  have ho := hu.elim id (fun hq=>(h.return_tie_band hz hb hs hf he hq).1)
  obtain ⟨r,s,i,hr,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,_,ha⟩ :=
    h.return_odd_loss hz hb hs hf he ho (.inl ⟨hx.1,ht⟩)
  obtain ⟨t,u,j,ht,g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈,g₉,_,hc'⟩ :=
    h.return_right_loss hz hb hs hf he ho hx (fun t h₀ _=>ht t h₀)
  apply hh
  refine ⟨r,s,i,t,u,j,hr,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,ht,g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈,g₉,?_⟩
  rintro rfl
  exact h.return_shared_loss hr hc (h.return_tie_loss hz hb hs hf he).1 ha hc'

end A211384Rounding
#print axioms A211384Rounding.Peak.return_shared_loss
#print axioms A211384Rounding.Peak.return_two_loss
