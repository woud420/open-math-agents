import A211384Track22FiniteCornerRiseShared

/-!
# A single earlier cancellation for a prime power loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def RiseSingle (p q z m s : Nat) :=
  ∃ i, PrimeCut z i ∧ m*risePart p q z i<Nat.gcd s (lossDiv p q i) ∧ m<riseSideCost p q z i

theorem Peak.rise_one (h : Peak p q z) {l : Finset Nat} (hl : l⊆primeRows z)
    (he : RiseCore p q z m s l) (hd : s.primeFactors.card≤1) :
    RiseSingle p q z m s := by
  have hz := Nat.zero_lt_of_lt h.base
  have hh := he.distinct (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large) hz
  have ht := Finset.card_pos.mpr he.used
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show l.card=1 by omega)
  have hi := Finset.mem_singleton_self i
  have hv := he.fails
  simp [riseNet,riseFloor,riseRetained] at hv
  refine ⟨i,(prime_rows_iff hz).mp (hl hi),hv,?_⟩
  obtain ⟨hu,hw⟩ := he.rows i hi
  have hx := Nat.lt_of_lt_of_le hv (Nat.le_trans (Nat.gcd_le_right _
    (loss_pos (Nat.zero_lt_of_lt h.pair.left.large) hu.1)) (h.rise_earlier hw hu.2.1))
  rw [←rise_part_mul p q z i,Nat.mul_comm m] at hx
  exact Nat.lt_of_mul_lt_mul_left hx

theorem Peak.rise_one_final (h : Peak p q z) (hc : ¬IsPrime z)
    (hd : lossDiv p q z∣riseZ p q z) (hs : (lossDiv p q z).primeFactors.card≤1) :
    RiseSingle p q z 1 (lossDiv p q z) := by
  obtain ⟨l,hl,he⟩ := h.rise_final hc hd
  exact h.rise_one hl he hs

theorem Peak.rise_one_repeat (h : Peak p p z) (hc : ¬IsPrime z)
    (ha : a (p*z)=modulus (p*z)) (hs : (lossDiv p p z).primeFactors.card≤1) :
    RiseSingle p p z 1 (lossDiv p p z) := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hz := Nat.zero_lt_of_lt h.base
  have hh := (rise_square_cover h.pair.left h.base hc ha).2
  rw [Nat.one_mul] at hh
  apply h.rise_one_final hc _ hs
  rw [need_greedy hp hp hz]
  exact Nat.dvd_trans (residual_dvd ..) hh

theorem Peak.rise_one_descent (h : Peak p p z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hd : (lossDiv p p z).primeFactors.card≤1)
    (hn : ¬RiseSingle p p z 1 (lossDiv p p z)) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨_,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  exact hn (h.rise_one_repeat (fun hh=>hc (prime_iff.mp hh)) ha hd)

end A211384Rounding
#print axioms A211384Rounding.Peak.rise_one
#print axioms A211384Rounding.Peak.rise_one_final
#print axioms A211384Rounding.Peak.rise_one_repeat
#print axioms A211384Rounding.Peak.rise_one_descent
