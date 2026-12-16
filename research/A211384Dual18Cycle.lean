import A211384Dual18Cover

/-!
# A cycle of distinctly labelled doubling losses

Every member of a minimal family with at least two deletions supplies
a different member. Following these suppliers gives a cycle. A prime
cannot label two distinct edges, since its donor is uniquely maximal.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {d p q r x y u v t k : ℕ} {S : Finset ℕ}

theorem Source.unique (h : Source d t S p q r) (h' : Source d t S u v r) : q=v := by
  by_contra hne
  exact (h.privateMax _ h'.donor (Ne.symm hne)).not_ge (h'.privateMax _ h.donor hne).le

theorem Source.gain_dvd (h : Source d t S p q r) (hs : S ⊆ d.primeFactors) :
    r∣gain (d/p) (d/q) :=
  h.needed.trans (share_dvd (row_pos (hs h.recipient)) ..)

theorem Source.demand (h : Source d t S p q r) : r∣need t (d/p) :=
  h.needed.trans (Nat.gcd_dvd_left ..)

theorem Source.quot (h : Source d t S p q r) : r∣mult 2 (d/p) :=
  h.demand.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..))

theorem Source.odd (h : Source d t S p q r) (ht : t=2 ∨ t=4) (hr : r≠2) :
    ¬r∣mult 2 (d/q) := by
  have h₀ : ¬r∣2 := fun hh => hr ((Nat.prime_dvd_prime_iff_eq h.prime Nat.prime_two).mp hh)
  have h₁ : ¬r∣t := by
    rcases ht with rfl|rfl
    · exact h₀
    exact fun hh => h₀ (h.prime.dvd_of_dvd_pow (n:=2) hh)
  intro hd
  have hx : (mult 2 (d/q)).gcd t * need t (d/q) = mult 2 (d/q) :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  rw [←hx] at hd
  exact h₁ (((h.prime.dvd_mul.mp hd).resolve_right h.absent).trans (Nat.gcd_dvd_right ..))

theorem Source.positive (h : Source d t S p q r) (hs : S ⊆ d.primeFactors) :
    1<gain (d/p) (d/q) :=
  h.prime.one_lt.trans_le (Nat.le_of_dvd (gain_pos (row_pos (hs h.recipient)) _) (h.gain_dvd hs))

/-- The last index repeats the initial deletion. All rows and all prime
labels before the repetition are distinct. -/
structure Cycle (d t : ℕ) (S : Finset ℕ) (k : ℕ) (row label : ℕ → ℕ) : Prop where
  large : 1<k
  back : row k=row 0
  step : ∀ i, Source d t S (row (i+1)) (row i) (label i)
  distinct : Set.InjOn row (Set.Iio k)
  primes : Set.InjOn label (Set.Iio k)

theorem MinimalFamily.cycle (h : MinimalFamily d t S) (ht : 0<t) (hc : 1<S.card) :
    ∃ k row label, Cycle d t S k row label := by
  classical
  obtain ⟨s,hs⟩ := h.inhabited
  have step (q : S) : ∃ p : S, ∃ r, Source d t S p q r := by
    obtain ⟨p,r,hp⟩ := h.source ht hc q.property
    exact ⟨⟨p,hp.recipient⟩,r,hp⟩
  choose f g hf using step
  let z : S := ⟨s,hs⟩
  have rep : ∃ i j : ℕ, i<j ∧ f^[j] z=f^[i] z := by
    obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] z)
    rcases hne.lt_or_gt with hh|hh
    · exact ⟨i,j,hh,he.symm⟩
    exact ⟨j,i,hh,he⟩
  obtain ⟨i,j,hij,he⟩ := rep
  let w := f^[i] z
  have hw : Function.IsPeriodicPt f (j-i) w := by
    change f^[j-i] (f^[i] z)=_
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel hij.le]
    exact he
  let l := Function.minimalPeriod f w
  have h₀ : 0<l := hw.minimalPeriod_pos (by omega)
  have h₁ : f^[l] w=w := Function.isPeriodicPt_minimalPeriod _ _
  have h₂ : 1<l := by
    by_contra! hh
    rw [show l=1 by omega,Function.iterate_one] at h₁
    exact (hf w).different (congrArg Subtype.val h₁)
  let row := fun i => (f^[i] w).val
  let label := fun i => g (f^[i] w)
  have hs' (i : ℕ) : Source d t S (row (i+1)) (row i) (label i) := by
    unfold row label
    rw [Function.iterate_succ_apply']
    exact hf _
  have h₃ : Set.InjOn row (Set.Iio l) := by
    intro i hi j hj h'
    exact Function.iterate_injOn_Iio_minimalPeriod (f:=f) (x:=w) hi hj (Subtype.ext h')
  refine ⟨l,row,label,h₂,?_,hs',h₃,?_⟩
  · exact congrArg Subtype.val h₁
  intro i hi j hj h'
  exact h₃ hi hj ((hs' i).unique (by rw [h'];exact hs' j))

end A211384Dual18
#print axioms A211384Dual18.MinimalFamily.cycle
