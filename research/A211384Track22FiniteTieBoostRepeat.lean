import A211384Track22FiniteTieBoostPrimes

/-!
# A disjoint charge for every projected quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The charge is paid in one q-block. The earlier quotient can be
chosen anywhere in the first half-block, or at q for even blocks. -/
theorem Prior.tie_charge (h : Prior n) (hq : 1<q) (hi : 1< i)
    (hn : 2*(q*i)≤n) (hd : 1<d) (hh : 2*d≤q ∨ d=q ∧ 2∣i) :
    Q 2 d*a (q*(i-1)) < Q 2 (q*i)*a (q*i) := by
  have hp : 0<q*(i-1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨m,hm,ho,hl,hu⟩ : ∃ m, 0<m ∧ ¬2∣m ∧ q*(i-1)≤m*d ∧ m*d<q*i := by
    rcases hh with hh|⟨rfl,he⟩
    · obtain ⟨m,hm,ho,hl,hu⟩ := odd_above (by omega : 0<d) hp
      rw [Nat.mul_sub,Nat.mul_one] at hp hu
      exact ⟨m,hm,ho,hl,by omega⟩
    exact ⟨i-1,by omega,by omega,by rw [Nat.mul_comm],by rw [Nat.mul_comm];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)⟩
  have hv := h.scale twoPrime hd hm (.inr ho) (by omega)
  have hw := Nat.mul_le_mul hv (term_mono hl)
  rw [quot] at hw ⊢
  have := gap (Nat.mul_le_mul_left 2 (Nat.le_of_lt hu))
  omega

theorem Peak.tie_charge (h : Peak 2 q z) (hi : 1< i) (he : z=r*i) (hr : 0<r)
    (ho : ¬2∣r) (hd : 1<d) (hh : 2*d≤q ∨ d=q ∧ 2∣z) :
    Q 2 d*a (q*(i-1)) < Q 2 z*a (q*i) := by
  have hl := Nat.le_mul_of_pos_left i hr
  have hu : 2*(q*i)≤2*q*z := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hh' : 2*d≤q ∨ d=q ∧ 2∣i := by
    rcases hh with hv|⟨hv,hz⟩
    · exact .inl hv
    rw [he] at hz
    exact .inr ⟨hv,(Nat.prime_two.dvd_mul.mp hz).resolve_left ho⟩
  refine Nat.lt_of_lt_of_le (h.before.tie_charge h.pair.right.large hi hu hd hh')
    (Nat.mul_le_mul_right _ ?_)
  by_cases ht : r=1
  · rw [ht,Nat.one_mul] at he
    rw [←he];exact Nat.le_of_lt h.loss
  exact h.tie_projection (by omega) (by omega : 1<r) ho he

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_charge
#print axioms A211384Rounding.Peak.tie_charge
