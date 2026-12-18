import A211384Odd20Hub

namespace A211384Odd20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


/-- Choose one maximizer of each prime label, independently of the
source. Repeated labels would force repeated successors on the cycle. -/
theorem loop (hd : 8≤d) (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p∈d.primeFactors, ∃ r i : ℕ, r.Prime ∧
      ∀ q∈d.primeFactors, (a (d/q)).factorization r=(M d).factorization r →
        p≠q ∧ R p q r i) :
    ∃ k, ∃ f g e : ℕ → ℕ, 1<k ∧ f k=f 0 ∧ Set.InjOn f (Set.Iio k) ∧
      Set.InjOn g (Set.Iio k) ∧ ∀ i, R (f i) (f (i+1)) (g i) (e i) := by
  classical
  let S := d.primeFactors
  have label (p : S) := step p p.property
  choose G E H using label
  have top (r : ℕ) : ∃ q : S, r.Prime → (a (d/q)).factorization r=(M d).factorization r := by
    obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show d≠1 by omega)
    by_cases hr : r.Prime
    · obtain ⟨q,hq,hq'⟩ := at_cofactor (show 3≤d by omega) hr
      exact ⟨⟨q,hq⟩,fun _ => hq'⟩
    exact ⟨⟨p,Nat.mem_primeFactors.mpr ⟨hp,hp',by omega⟩⟩,fun h => (hr h).elim⟩
  choose Q hQ using top
  let F (p : S) := Q (G p)
  have edge (p : S) : (p:ℕ)≠(F p:ℕ) ∧ R p (F p) (G p) (E p) :=
    (H p).2 _ (F p).property (hQ _ (H p).1)
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show d≠1 by omega)
  let z : S := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hp',by omega⟩⟩
  have rep : ∃ i j : ℕ, i<j ∧ F^[j] z=F^[i] z := by
    obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => F^[i] z)
    rcases hne.lt_or_gt with hh|hh
    · exact ⟨i,j,hh,he.symm⟩
    exact ⟨j,i,hh,he⟩
  obtain ⟨i,j,hij,he⟩ := rep
  let w := F^[i] z
  have hw : Function.IsPeriodicPt F (j-i) w := by
    change F^[j-i] (F^[i] z)=_
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel hij.le]
    exact he
  let k := Function.minimalPeriod F w
  have h₀ : 0<k := hw.minimalPeriod_pos (by omega)
  have h₁ : F^[k] w=w := Function.isPeriodicPt_minimalPeriod _ _
  have h₂ : 1<k := by
    by_contra! hh
    rw [show k=1 by omega,Function.iterate_one] at h₁
    exact (edge w).1 (congrArg Subtype.val h₁.symm)
  let f := fun i => (F^[i] w).val
  let g := fun i => G (F^[i] w)
  let e := fun i => E (F^[i] w)
  refine ⟨k,f,g,e,h₂,congrArg Subtype.val h₁,?_,?_,?_⟩
  · intro i hi j hj h'
    exact Function.iterate_injOn_Iio_minimalPeriod (f:=F) (x:=w) hi hj (Subtype.ext h')
  · intro i hi j hj h'
    have hn : F^[i+1] w=F^[j+1] w := by
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact congrArg Q h'
    have back (n : ℕ) : F^[k-1] (F^[n+1] w)=F^[n] w := by
      rw [←Function.iterate_add_apply,show k-1+(n+1)=n+k by omega,
        Function.iterate_add_apply,h₁]
    have hm : F^[i] w=F^[j] w := (back i).symm.trans ((congrArg (F^[k-1]) hn).trans (back j))
    exact Function.iterate_injOn_Iio_minimalPeriod (f:=F) (x:=w) hi hj hm
  intro i
  unfold f g e
  rw [Function.iterate_succ_apply']
  exact (edge _).2

theorem reroute (h : Transfer d p t r i) (hq : q∈d.primeFactors)
    (hq' : (a (d/q)).factorization r=(M d).factorization r)
    (hd : 8≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1)) :
    Transfer d p q r i := by
  have hy := pos _ (row_pos hq)
  have hx := pos _ (row_pos h.finish)
  have hz := pos _ (Nat.mul_pos (show 0<strideHalf p by unfold strideHalf;omega) (row_pos h.start))
  have hs := (h.prime.pow_dvd_iff_le_factorization (missing_pos _ hx).ne').mp h.remains
  rw [val_missing hx hz,h.reaches] at hs
  have ht : a (2*d) ∣ 4*M d := by
    rw [mult_eq 2 d,hv]
    rcases (drop_two hd hv hw).2.1 with hh|hh
    · rw [hh];exact ⟨2,by ring⟩
    rw [hh];exact dvd_of_eq (by ring)
  have h₅ := (term_dvd (Nat.mul_dvd_mul_left 2
    (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)))).trans ht
  have h₆ := (Nat.factorization_le_iff_dvd (pos _ (Nat.mul_pos (by decide : 0<2)
    (row_pos hq))).ne' (Nat.mul_pos (by decide : 0<4) (modulus_pos (by omega : 3≤d))).ne').mpr h₅ r
  have h₇ := (by decide : 0<2).trans_le (mult_lower (row_pos hq) 2)
  rw [mult_eq,Nat.factorization_mul h₇.ne' hy.ne',Nat.factorization_mul (by decide : (4:ℕ)≠0)
    (modulus_pos (by omega : 3≤d)).ne',Finsupp.add_apply,Finsupp.add_apply,hq'] at h₆
  refine ⟨h.start,hq,?_,h.prime,h.large,?_,hq',by omega⟩
  · rintro rfl
    exact h.strict.2.ne hq'
  rw [h.prime.pow_dvd_iff_le_factorization (missing_pos _ hy).ne',val_missing hy hz,hq']
  exact hs

theorem distinct (hd : 8≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1)) :
    ∃ k f g e, Circuit d k f g e ∧ Set.InjOn g (Set.Iio k) := by
  have step (p) (hp : p∈d.primeFactors) :
      ∃ r i : ℕ, r.Prime ∧ ∀ q∈d.primeFactors, (a (d/q)).factorization r=(M d).factorization r →
        p≠q ∧ Transfer d p q r i := by
    obtain ⟨t,r,i,h⟩ := transfer hd hv hw hp
    refine ⟨r,i,h.prime,fun q hq hq' => ?_⟩
    have h' := reroute h hq hq' hd hv hw
    exact ⟨h'.different,h'⟩
  obtain ⟨k,f,g,e,h₁,h₂,h₃,h₄,h₅⟩ := loop hd _ step
  exact ⟨k,f,g,e,⟨h₁,h₂,h₃,h₅,fun i => (h₅ i).next (h₅ (i+1))⟩,h₄⟩

theorem joint_cycle (h : Bounded d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1)) :
    ∃ k f g e, Circuit d k f g e ∧ Set.InjOn g (Set.Iio k) ∧
      ∀ i, Joint d (f i) (f (i+1)) (g i) (e i) := by
  have step (p) (hp : p∈d.primeFactors) :
      ∃ r i : ℕ, r.Prime ∧ ∀ q∈d.primeFactors, (a (d/q)).factorization r=(M d).factorization r →
        p≠q ∧ Joint d p q r i := by
    obtain ⟨r,i,hr,hh⟩ := choose_prime h hv hw hp
    exact ⟨r,i,hr,fun q hq hq' => ⟨(hh q hq hq').different,hh q hq hq'⟩⟩
  obtain ⟨k,f,g,e,h₁,h₂,h₃,h₄,h₅⟩ := loop (show 8≤d by have := h.size;omega) _ step
  exact ⟨k,f,g,e,⟨h₁,h₂,h₃,fun i => (h₅ i).toTransfer,fun i =>
    (h₅ i).toTransfer.next (h₅ (i+1)).toTransfer⟩,h₄,h₅⟩

end A211384Odd20
#print axioms A211384Odd20.distinct
#print axioms A211384Odd20.joint_cycle
