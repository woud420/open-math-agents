import A211384Track22FiniteReturnPair

/-!
# No factor-size hypothesis for two-prime losses outside an explicit pair list
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnFront (p z : Nat) :=
  (p=2 ∧ 3∣z ∧ 5∣z) ∨
  (p=3 ∧ 5∣z ∧ (7∣z ∨ 11∣z ∨ 13∣z)) ∨
  (5≤p ∧ ∃ r∈z.primeFactors, ∃ s∈z.primeFactors,
    p<r ∧ r<s ∧ r≤p^2 ∧ s<p*r ∧ ¬ReturnEdge p r s)

theorem ReturnClose.front (h : ReturnClose p z) (hp : IsPrime p) : ReturnFront p z := by
  obtain ⟨r,hr,s,hs,hl,hi,hh⟩ := h
  obtain ⟨hr',hd,_⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨hs',he,_⟩ := Nat.mem_primeFactors.mp hs
  by_cases ha : p=2
  · subst p
    obtain ⟨rfl,rfl⟩ := return_edge_binary (prime_iff.mpr hr') (prime_iff.mpr hs') hl hi hh
    exact .inl ⟨rfl,hd,he⟩
  by_cases hb : p=3
  · subst p
    obtain ⟨rfl,h₁⟩ := return_edge_three (prime_iff.mpr hr') (prime_iff.mpr hs') hl hi hh
    exact .inr (.inl ⟨rfl,hd,by rcases h₁ with rfl|rfl|rfl <;> omega⟩)
  have ho := hp.large
  have hu := odd_prime_not_even hp (by omega)
  obtain ⟨hr₀,hs₀⟩ := return_edge_odd hp (by omega) hl hi hh
  exact .inr (.inr ⟨by omega,r,hr,s,hs,hl,hi,hr₀,hs₀,hh⟩)

theorem Peak.return_pair_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hp : ReturnRough p z 1)
    (ht : (requirement p q z).primeFactors.card≤2)
    (hh : a (z-1)<6*(slots p q z+1)) (he : ¬ReturnFront p z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hi := h.pair.left.large
  have hj := h.pair.right.large
  have hd := Nat.dvd_trans (need_flip hi hj (by omega : 0<z)) (Nat.gcd_dvd_left ..)
  have hk := corner_slot_limit hi hj (by omega : 0<z)
  exact he ((h.return_pair_charge hz hc hs hf hp hd ht (by omega)).front h.pair.left)

theorem Peak.return_pair_window (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hp : ReturnRough p z 1)
    (ht : (lossDiv p q z).primeFactors.card≤2) (he : ¬ReturnFront p z)
    (hh : a z≤8*(a (z-1)+4)) (hn : Q p z≠2*Q p (q*z)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hb : 6*lossDiv p q z≤a (z-1) := by
    by_contra! hl
    exact he ((h.return_pair_charge hz hc hs hf hp (residual_dvd ..) ht hl).front h.pair.left)
  have hx : 0<lossDiv p q z := loss_pos (by have := h.pair.left.large;omega) (by omega)
  have := h.return_margin hz hs hf hn (b:=5) (by omega) (by decide)
  omega

end A211384Rounding
#print axioms A211384Rounding.ReturnClose.front
#print axioms A211384Rounding.Peak.return_pair_descent
#print axioms A211384Rounding.Peak.return_pair_window
