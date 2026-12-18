import A211384Bit19Reach

/-!
# Surviving factors in every recovery and cycles of distinct prime divisors
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

variable {s j : ℕ}
theorem Transfer.next (h : Transfer d p q r i) (g : Transfer d q t s j) : r≠s := by
  rintro rfl
  exact (g.strict.2.ne h.reaches)

theorem Transfer.recovered (h : Transfer d p q r i) (hd : 8≤d)
    (hv : mult 2 d=2) (ha : a d=B*M d) (j : ℕ) :
    r^i∣AnyJump.lowerTerms p (d/p) 2 2 B j ∧
    ¬r∣AnyJump.lowerTerms q (d/q) 2 2 B j := by
  have hm := modulus_pos (show 3≤d by omega)
  have hb : 0<B := Nat.pos_of_mul_pos_right ((pos d (by omega)).trans_eq ha)
  have he (u : ℕ) (hu : u∈d.primeFactors) :
      a (d/u)*AnyJump.lowerTerms u (d/u) 2 2 B j=M d := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [mul_left_comm,←row_exact (by omega) hu (by decide : 0<2) ha hv j,mul_comm,
      ←mult_eq,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hu),ha]
  have hy := pos _ (row_pos h.finish)
  refine ⟨h.earlier.1.trans ((lift_iff hy).mp ?_),?_⟩
  · rw [he _ h.start,←basis_eq (by omega : 0<d)]
    exact dvd_lcm h.finish
  have hh := he _ h.finish
  have hq := h.reaches
  have ht := Nat.pos_of_mul_pos_left (hm.trans_eq hh.symm)
  rw [←hh,Nat.factorization_mul hy.ne' ht.ne',Finsupp.add_apply] at hq
  intro hs
  have := (h.prime.pow_dvd_iff_le_factorization (k:=1) ht.ne').mp (by simpa)
  omega

structure Circuit (d k : ℕ) (f g e : ℕ → ℕ) : Prop where
  length : 1<k
  closes : f k=f 0
  distinct : Set.InjOn f (Set.Iio k)
  edge : ∀ i, Transfer d (f i) (f (i+1)) (g i) (e i)
  labels : ∀ i, g i≠g (i+1)

theorem circuit (hd : 8≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1)) :
    ∃ k f g e, Circuit d k f g e := by
  classical
  let S := d.primeFactors
  have step (p : S) : ∃ q : S, ∃ r i, Transfer d p q r i := by
    obtain ⟨q,r,i,h⟩ := transfer hd hv hw p.property
    exact ⟨⟨q,h.finish⟩,r,i,h⟩
  choose F G E H using step
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show d≠1 by omega)
  let z : S := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hp',by omega⟩⟩
  have rep : ∃ i j : ℕ, i<j ∧ F^[j] z=F^[i] z := by
    obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => F^[i] z)
    rcases hne.lt_or_gt with hh|hh
    · exact ⟨i,j,hh,he.symm⟩
    exact ⟨j,i,hh,he⟩
  obtain ⟨i,j,hij,he⟩ := rep
  let w := F^[i] z
  have hw' : Function.IsPeriodicPt F (j-i) w := by
    change F^[j-i] (F^[i] z)=_
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel hij.le]
    exact he
  let k := Function.minimalPeriod F w
  have h₀ : 0<k := hw'.minimalPeriod_pos (by omega)
  have h₁ : F^[k] w=w := Function.isPeriodicPt_minimalPeriod _ _
  have h₂ : 1<k := by
    by_contra! hh
    rw [show k=1 by omega,Function.iterate_one] at h₁
    exact (H w).different (congrArg Subtype.val h₁.symm)
  let f := fun i => (F^[i] w).val
  let g := fun i => G (F^[i] w)
  let e := fun i => E (F^[i] w)
  have edge (i : ℕ) : Transfer d (f i) (f (i+1)) (g i) (e i) := by
    unfold f g e
    rw [Function.iterate_succ_apply']
    exact H _
  refine ⟨k,f,g,e,h₂,congrArg Subtype.val h₁,?_,edge,fun i => (edge i).next (edge (i+1))⟩
  intro i hi j hj h'
  exact Function.iterate_injOn_Iio_minimalPeriod (f:=F) (x:=w) hi hj (Subtype.ext h')

end A211384Bit19
#print axioms A211384Bit19.Transfer.next
#print axioms A211384Bit19.Transfer.recovered
#print axioms A211384Bit19.circuit
