import A211384Track22FinitePowerSpacing

/-!
# Packing divisors of an exact product

The number of divisors is at most log₂(n+1). Each additional
distinct prime at least doubles the number of divisors.
-/

namespace A211384Rounding.PowerLoss.ExactFactors

variable {n r s b x : ℕ}

theorem pack (D : Finset ℕ) (hb : ∀ u ∈ D, 0 < u ∧ u ≤ b)
    (hs : ∀ u ∈ D, ∀ v ∈ D, u < v → 2*u < v) :
    2^D.card ≤ b+1 := by
  induction D using Finset.induction_on_max generalizing b with
  | empty => simp
  | insert u D hi ih =>
    have hu := hb u (Finset.mem_insert_self ..)
    have hn : u ∉ D := fun h => (hi u h).false
    have hD : ∀ v ∈ D, 0 < v ∧ v ≤ (u-1)/2 := by
      intro v hv
      have hv' : v ∈ insert u D := Finset.mem_insert_of_mem hv
      have := hs v hv' u (Finset.mem_insert_self ..) (hi v hv)
      exact ⟨(hb v hv').1,by omega⟩
    have ht := ih hD (fun _ ha _ hc => hs _ (Finset.mem_insert_of_mem ha) _
      (Finset.mem_insert_of_mem hc))
    rw [Finset.card_insert_of_notMem hn,pow_succ]
    omega

theorem divisors (h : ExactFactors n) (hr : r.Prime) (hs : a n = r^s)
    (hx : x ∣ n) : 2^x.divisors.card ≤ x+1 := by
  have hx' := Nat.pos_of_dvd_of_pos hx h.pos
  apply pack
  · intro d hd
    have ht := (Nat.mem_divisors.mp hd).1
    exact ⟨Nat.pos_of_dvd_of_pos ht hx',Nat.le_of_dvd hx' ht⟩
  intro u hu v hv hl
  exact h.power_spacing hr hs (Nat.dvd_trans (Nat.mem_divisors.mp hu).1 hx)
    (Nat.dvd_trans (Nat.mem_divisors.mp hv).1 hx) hl

theorem count (h : ExactFactors n) (hr : r.Prime) (hs : a n = r^s)
    (hx : x ∣ n) : 2^(2^x.primeFactors.card) ≤ x+1 := by
  have hx' := (Nat.pos_of_dvd_of_pos hx h.pos).ne'
  apply le_trans _ (h.divisors hr hs hx)
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.card_divisors hx', ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  obtain ⟨hp',hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have := hp'.factorization_pos_of_dvd hx' hpd
  omega

theorem lower_if_38 (h : ExactFactors n) (hr : r.Prime) (hs : a n = r^s)
    (hk : 38 ≤ n.primeFactors.card) : 274877906944 ≤ (n+1).log2 := by
  have ht := (Nat.le_log2 (Nat.succ_ne_zero n)).mpr (h.count hr hs (dvd_refl n))
  exact le_trans (by decide : 274877906944 ≤ 2^38)
    (le_trans (Nat.pow_le_pow_right (by decide) hk) ht)

end A211384Rounding.PowerLoss.ExactFactors

#print axioms A211384Rounding.PowerLoss.ExactFactors.count
#print axioms A211384Rounding.PowerLoss.ExactFactors.lower_if_38
