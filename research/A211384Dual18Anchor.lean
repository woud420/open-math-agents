import A211384Dual18Weights
import A211384TripleExactProduct

/-!
# The smallest divisor attaining a prescribed valuation
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem val_le (hx : 0<x) (hy : 0<y) (h : x∣y) (t : ℕ) : val x t ≤ val y t :=
  (Nat.factorization_le_iff_dvd (pos _ hx).ne' (pos _ hy).ne').mpr (term_dvd h) t

/-- The first divisor where the top exponent of t occurs. -/
structure Anchor (d t u : ℕ) : Prop where
  positive : 0<u
  divides : u∣d
  proper : u<d
  top : val u t = val d t
  first : ∀ z, 0<z → z∣d → z<u → val z t < val d t

theorem find_anchor (hd : 3≤d) (ha : a d=M d) (ht : t.Prime) :
    ∃ u, Anchor d t u := by
  obtain ⟨q,hq,hq'⟩ := at_cofactor hd ht
  rw [←ha] at hq'
  have hex : ∃ u, 0<u ∧ u∣d ∧ val u t=val d t :=
    ⟨d,by omega,dvd_refl _,rfl⟩
  obtain ⟨hpos,hdiv,he⟩ := Nat.find_spec hex
  have h₀ := Nat.div_lt_self (by omega : 0<d) (Nat.prime_of_mem_primeFactors hq).one_lt
  refine ⟨Nat.find hex,hpos,hdiv,(Nat.find_min' hex
    ⟨row_pos hq,Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq),hq'⟩).trans_lt h₀,he,?_⟩
  intro z hz hzd hzu
  exact lt_of_le_of_ne (val_le hz (by omega) hzd t) (fun hh =>
    Nat.find_min hex hzu ⟨hz,hzd,hh⟩)

variable {u w : ℕ}

theorem Anchor.primitive (h : Anchor d t u) (hu : 3≤u) (ht : t.Prime) :
    t ∣ weight u := by
  obtain ⟨q,hq,hq'⟩ := at_cofactor hu ht
  have h₀ := h.first _ (row_pos hq)
    ((Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)).trans h.divides)
    (Nat.div_lt_self h.positive (Nat.prime_of_mem_primeFactors hq).one_lt)
  rw [←h.top,val,hq',val,←weight_eq hu,
    Nat.factorization_mul (modulus_pos hu).ne' (weight_pos hu).ne',Finsupp.add_apply] at h₀
  by_contra hh
  rw [Nat.factorization_eq_zero_of_not_dvd hh] at h₀
  omega

theorem Anchor.at_deletion (h : Anchor d t u) (ha : a d=M d)
    (hp : p∈d.primeFactors) (hu : u∣d/p) : topAt d t d.primeFactors p := by
  have hd : 0<d := h.positive.trans h.proper
  rw [topAt,basis_eq hd,←ha]
  exact le_antisymm (h.top.symm.le.trans (val_le h.positive (row_pos hp) hu _))
    (val_le (row_pos hp) hd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)) _)

theorem Anchor.deletion (h : Anchor d t u) : ∃ p∈d.primeFactors, u∣d/p := by
  have h₀ := Nat.mul_div_cancel' h.divides
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (n:=d/u) (by
    intro hh;rw [hh,mul_one] at h₀;exact h.proper.ne h₀)
  have hp₁ := hp'.trans (Nat.div_dvd_of_dvd h.divides)
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hp₁,(h.positive.trans h.proper).ne'⟩,
    (Nat.dvd_div_iff_mul_dvd hp₁).mpr (by
      have hh := (Nat.dvd_div_iff_mul_dvd h.divides).mp hp'
      rw [mul_comm] at hh
      exact hh)⟩

theorem Anchor.coprime (h : Anchor d t u) (h' : Anchor d k w)
    (hn : ∀ p∈d.primeFactors, u∣d/p → w∣d/p → False) :
    (d/u).Coprime (d/w) := by
  by_contra he
  obtain ⟨p,hp,hp',hp''⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
  have hp₁ := hp'.trans (Nat.div_dvd_of_dvd h.divides)
  have h₀ := (Nat.dvd_div_iff_mul_dvd h.divides).mp hp'
  have h₁ := (Nat.dvd_div_iff_mul_dvd h'.divides).mp hp''
  rw [mul_comm] at h₀ h₁
  exact hn p (Nat.mem_primeFactors.mpr ⟨hp,hp₁,(h.positive.trans h.proper).ne'⟩)
    ((Nat.dvd_div_iff_mul_dvd hp₁).mpr h₀) ((Nat.dvd_div_iff_mul_dvd hp₁).mpr h₁)

theorem Anchor.length (h : Anchor d t u) (h' : Anchor d k w)
    (hc : (d/u).Coprime (d/w)) : u.lcm w=d := by
  have h₀ := Nat.mul_div_cancel' h.divides
  have h₁ := Nat.mul_div_cancel' h'.divides
  have h₂ := A211384Short.Triple.complement (h.positive.trans h.proper) h₀ h₁
  rw [Nat.Coprime.gcd_eq_one hc,mul_one] at h₂
  exact h₂

end A211384Dual18
#print axioms A211384Dual18.find_anchor
#print axioms A211384Dual18.Anchor.primitive
#print axioms A211384Dual18.Anchor.length
