import A211384Track22FiniteSpanGridLadder

/-!
# Simultaneous bounds for every dyadic prime power
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i j B : Nat}

def spanLevel (r j : Nat) := r^(2^j)
def spanClimb (p r j : Nat) := Nat.log (2*p+1) (spanLevel r j)
def spanEntry (p x r j : Nat) := Q p (x/spanLevel r j)^spanClimb p r j
def spanColumn (p x r : Nat) := ∏ j∈Finset.range (spanLadder x r),spanEntry p x r j
def spanTable (p x : Nat) := ∏ r∈x.primeFactors,spanColumn p x r

theorem span_level_dvd (hr : r∈x.primeFactors) (hj : j<spanLadder x r) :
    spanLevel r j∣x := by
  obtain ⟨hr,hd,hn⟩ := Nat.mem_primeFactors.mp hr
  have h₀ := Nat.log2_self_le (hr.factorization_pos_of_dvd hn hd).ne'
  exact (hr.pow_dvd_iff_le_factorization hn).mpr
    (Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_lt_succ (by exact hj))) h₀)

theorem span_level_steps (_hp : 1<p) (hr : r∈x.primeFactors) :
    (2*p+1)^spanClimb p r j≤spanLevel r j := by
  have hv := (Nat.mem_primeFactors.mp hr).1.pos
  exact Nat.pow_log_le_self _ (Nat.pow_pos hv).ne'

theorem span_level_proper (hp : IsPrime p) (hs : SmallFour (p*x))
    (hr : r∈x.primeFactors) (hj : j<spanLadder x r) :
    1<x/spanLevel r j := by
  have hv := Nat.mem_primeFactors.mp hr
  have hx : 0<x := by omega
  have hd := span_level_dvd hr hj
  have hh := Nat.div_pos (Nat.le_of_dvd hx hd) (Nat.pos_of_dvd_of_pos hd hx)
  obtain ⟨a,b,c,d,ha,hb,hc,_,h₁,h₂,_⟩ := hs
  have hs : ∃ s, Factor (p*x) s ∧ s≠p ∧ s≠r := by
    by_cases h₃ : a≠p ∧ a≠r
    · exact ⟨a,ha,h₃⟩
    by_cases h₄ : b≠p ∧ b≠r
    · exact ⟨b,hb,h₄⟩
    exact ⟨c,hc,by omega,by omega⟩
  obtain ⟨s,hs,he,hg⟩ := hs
  by_contra! hl
  have he' := Nat.mul_div_cancel' hd
  rw [show x/spanLevel r j=1 by omega,Nat.mul_one] at he'
  have ht' := (prime_iff.mp hs.prime).dvd_mul.mp hs.dvd
  have h₅ : ¬s∣p := by
    intro hh
    have := hs.prime.large
    exact he ((hp.factors _ hh).resolve_left (by omega))
  have hv' := ht'.resolve_left h₅
  rw [←he',spanLevel] at hv'
  exact hg (((prime_iff.mpr hv.1).factors _ ((prime_iff.mp hs.prime).dvd_of_dvd_pow hv')).resolve_left
    (by have := hs.prime.large;omega))

theorem span_entry_pos (hp : 0<p) (hx : 0<x) (hr : r∈x.primeFactors)
    (hj : j<spanLadder x r) : 0<spanEntry p x r j := by
  have hd := span_level_dvd hr hj
  exact Nat.pow_pos (q_pos hp (Nat.div_pos (Nat.le_of_dvd hx hd)
    (Nat.pos_of_dvd_of_pos hd hx)))

theorem span_table_pos (hp : 0<p) (hx : 0<x) : 0<spanTable p x :=
  Finset.prod_pos fun _ hr=>Finset.prod_pos fun _ hj=>span_entry_pos hp hx hr (Finset.mem_range.mp hj)

theorem Prior.span_table (h : Prior n) (hp : IsPrime p) (_hx : 1<x)
    (hs : SmallFour (p*x)) (hv : x≤v) (hn : v<n) :
    spanTable p x ≤ a v^spanLength x := by
  rw [spanTable,spanLength,←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro r hr
  unfold spanColumn
  have he : a v^spanLadder x r=∏ _∈Finset.range (spanLadder x r),a v := by
    rw [Finset.prod_const,Finset.card_range]
  rw [he]
  apply Finset.prod_le_prod'
  intro j hj
  have hi := span_level_proper hp hs hr (Finset.mem_range.mp hj)
  have hd := span_level_dvd hr (Finset.mem_range.mp hj)
  apply Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (Nat.zero_lt_of_lt hi)))
  apply h.tie_repeat_fee hp.large hi _ hn
  apply Nat.le_trans (Nat.mul_le_mul_right _ (span_level_steps hp.large hr))
  rw [Nat.mul_div_cancel' hd]
  exact hv

end A211384Rounding
#print axioms A211384Rounding.span_level_dvd
#print axioms A211384Rounding.span_entry_pos
#print axioms A211384Rounding.span_table_pos
#print axioms A211384Rounding.Prior.span_table
