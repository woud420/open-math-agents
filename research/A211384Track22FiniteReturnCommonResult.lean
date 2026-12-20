import A211384Track22FiniteReturnCommonTernary

/-!
# At multipliers two and three an odd base needs all three small odd primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnSixTable (z b : Nat) :=
  ReturnCommon 2 3 z b 3 5 5 7 ∨ ReturnCommon 2 3 z b 3 5 7 5

theorem Peak.return_common_six (h : Peak 2 3 z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 3 z).oneSided (a (z-1)+2)) (hf : (test 2 3 z).fits (a (z-1)+2))
    (ho : ¬2∣z) (hd : b∣requirement 2 3 z) (ht : b.primeFactors.card≤2)
    (hy : a (z-1)<6*b) : ReturnSixTable z b := by
  have hh (r : Nat) (hr : r∈z.primeFactors) : 2<r := by
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hr
    exact lt_of_le_of_ne h₁.two_le (by rintro rfl;exact ho h₂)
  have hp : ReturnRough 2 z 1 := by
    intro r hr _
    simpa using hh r hr
  have hq : ReturnRough 3 z 1 := by
    intro r hr he
    have := hh r hr
    simpa using (by omega : 3<r)
  obtain ⟨r,s,u,v,he⟩ := h.return_common_pair hz hc hs hf hp hq hd ht hy
  have h₁ {r s u v : Nat} (he : ReturnCommon 2 3 z b r s u v) (hl : r<s) :
      ReturnSixTable z b := by
    have ⟨hr,ht,_,_,hr',_,_⟩ := he
    obtain ⟨rfl,rfl⟩ := return_edge_binary (prime_iff.mpr (Nat.mem_primeFactors.mp hr).1)
      (prime_iff.mpr (Nat.mem_primeFactors.mp ht).1) hr' hl (he.compact h hz hc hs hf hy).2
    rcases he.ternary h hz hc hs hf hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl he
    exact .inr he
  exact (lt_or_gt_of_ne (he.compact h hz hc hs hf hy).1).elim (h₁ he) (h₁ he.exch)

theorem ReturnSixTable.dvd (h : ReturnSixTable z b) : 105∣z := by
  have hh : 3∈z.primeFactors ∧ 5∈z.primeFactors ∧ 7∈z.primeFactors := by
    rcases h with hv|hv
    · exact ⟨hv.1,hv.2.1,hv.2.2.2.1⟩
    exact ⟨hv.1,hv.2.1,hv.2.2.1⟩
  have := (Nat.mem_primeFactors.mp hh.1).2.1
  have := (Nat.mem_primeFactors.mp hh.2.1).2.1
  have := (Nat.mem_primeFactors.mp hh.2.2).2.1
  omega

theorem Peak.return_six_descent (h : Peak 2 3 z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 3 z).oneSided (a (z-1)+2)) (ho : ¬2∣z) (hn : ¬105∣z)
    (hh : ((requirement 2 3 z).primeFactors.card≤2 ∧ a (z-1)<6*(slots 2 3 z+1)) ∨
      ((lossDiv 2 3 z).primeFactors.card≤2 ∧ a z≤8*(a (z-1)+4) ∧ Q 2 z≠2*Q 2 (3*z))) :
    FailedComposite 2 3 z ∧ Earlier (2*3*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  rcases hh with ⟨ht,hl⟩|⟨ht,hl,he⟩
  · have := corner_slot_limit (by decide : 1<2) (by decide : 1<3) (by omega : 0<z)
    exact hn (h.return_common_six hz hc hs hf ho (Nat.dvd_refl _) ht (by omega)).dvd
  have hd : lossDiv 2 3 z∣requirement 2 3 z := by
    rw [need_greedy (by decide) (by decide) (by omega)]
    exact residual_dvd ..
  have hb : 6*lossDiv 2 3 z≤a (z-1) := by
    by_contra! hy
    exact hn (h.return_common_six hz hc hs hf ho hd ht hy).dvd
  have := loss_pos (q:=3) (by decide : 0<2) (by omega : 0<z)
  have := h.return_margin hz hs hf he (b:=5) (by omega) (by decide)
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.return_common_six
#print axioms A211384Rounding.ReturnSixTable.dvd
#print axioms A211384Rounding.Peak.return_six_descent
