import A211384Super

/-!
# Selecting earlier prime indices by coloring their prime factors

At a prime index i≥3 the supports of a(i) and a(i−1) are disjoint.
Choose a set of red primes. Keep i when all primes dividing a(i) are
red and no prime dividing a(i−1) is red. Averaging shows there is a
coloring retaining at least a 2^(-4d) fraction whenever both terms
are at most d^d. For retained i,j, a(i) is coprime to a(j−1).
-/

namespace A211384Color
open Finset Filter SuperGrowth OMA.S_oeis_a211384

set_option maxHeartbeats 1200000

theorem support {n d : ℕ} (hd : 1 < d) (hn : 0<n) (hu : n≤d^d) :
    #n.primeFactors ≤ 2*d := by
  let S := n.primeFactors \ range d
  have he : n.primeFactors ⊆ range d ∪ S := by
    intro q hq
    by_cases h : q ∈ range d
    · exact mem_union.mpr (.inl h)
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hq,h⟩))
  have hs : d^(#S) ≤ d^d := by
    rw [←prod_const]
    apply le_trans _ hu
    apply le_trans _ (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
    refine le_trans ?_ (Nat.le_of_dvd ?_ (prod_dvd_prod_of_subset _ _ _ (sdiff_subset
      (s:=n.primeFactors) (t:=range d))))
    · apply Finset.prod_le_prod
      intro q hq
      exact le_of_not_gt fun h => (mem_sdiff.mp hq).2 (mem_range.mpr h)
    · exact prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have hl := (Nat.pow_le_pow_iff_right hd).mp hs
  exact (card_le_card he).trans ((card_union_le ..).trans (by rw [card_range];omega))

def Keeps (U V R : Finset ℕ) : Prop := U ⊆ R ∧ Disjoint V R

open scoped Classical in
theorem weight {U V W : Finset ℕ} {d : ℕ} (hu : #U+#V ≤ d)
    (hw : U∪V ⊆ W) (hd : Disjoint V U) :
    #W.powerset ≤ 2^d * #(W.powerset.filter (Keeps U V)) := by
  let S := W \ (U∪V)
  have hs : #W ≤ d + #S := by
    have ht := card_sdiff_add_card_eq_card hw
    unfold S
    have := card_union_le U V
    omega
  have h₁ : #S.powerset ≤ #(W.powerset.filter (Keeps U V)) := by
    apply card_le_card_of_injOn (fun R => U ∪ R)
    · intro R hR
      have hR' : R ⊆ S := mem_powerset.mp hR
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset
        (fun q hq => hw (mem_union.mpr (.inl hq))) (hR'.trans sdiff_subset)),
        subset_union_left,disjoint_left.mpr ?_⟩
      intro q hq h
      rcases mem_union.mp h with h|h
      · exact disjoint_left.mp hd hq h
      exact (mem_sdiff.mp (hR' h)).2 (mem_union.mpr (.inr hq))
    intro R hR T hT h
    have hR' : R ⊆ S := mem_powerset.mp hR
    have hT' : T ⊆ S := mem_powerset.mp hT
    change U∪R=U∪T at h
    ext q
    by_cases hq : q ∈ U
    · exact iff_of_false (fun hr => (mem_sdiff.mp (hR' hr)).2 (mem_union.mpr (.inl hq)))
        (fun ht => (mem_sdiff.mp (hT' ht)).2 (mem_union.mpr (.inl hq)))
    simpa [hq] using show q∈U∪R ↔ q∈U∪T by rw [h]
  rw [card_powerset]
  rw [card_powerset] at h₁
  exact (Nat.pow_le_pow_right (by decide) hs).trans
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ h₁)

open scoped Classical in
theorem color (S : Finset ℕ) (U V : ℕ → Finset ℕ) {d : ℕ}
    (h : ∀ i ∈ S, #(U i)+#(V i) ≤ d ∧ Disjoint (V i) (U i)) :
    ∃ T : Finset ℕ, T ⊆ S ∧ #S ≤ 2^d * #T ∧
      ∀ i ∈ T, ∀ j ∈ T, Disjoint (V i) (U j) := by
  let W := S.biUnion (fun i => U i∪V i)
  let K := fun i R => Keeps (U i) (V i) R
  have hw (i : ℕ) (hi : i ∈ S) : #W.powerset ≤ 2^d * #(W.powerset.filter (K i)) :=
    weight (h i hi).1 (fun _ ht => mem_biUnion.mpr ⟨i,hi,ht⟩) (h i hi).2
  have hs : ∑ _ ∈ W.powerset, #S ≤ ∑ R ∈ W.powerset, 2^d * #(S.filter fun i => K i R) := by
    have h₁ := sum_le_sum hw
    simp only [card_filter] at h₁ ⊢
    rw [←mul_sum,sum_comm]
    rw [←mul_sum] at h₁
    simpa only [sum_const,smul_eq_mul,mul_comm] using h₁
  obtain ⟨R,_,hR⟩ := exists_le_of_sum_le (powerset_nonempty _) hs
  refine ⟨_,filter_subset _ _,hR,?_⟩
  intro i hi j hj
  have hi' : Keeps (U i) (V i) R := (mem_filter.mp hi).2
  have hj' : Keeps (U j) (V j) R := (mem_filter.mp hj).2
  exact hi'.2.mono_right hj'.1

theorem select {S : Finset ℕ} {d : ℕ} (hd : 1 < d)
    (h : ∀ i ∈ S, 3 ≤ i ∧ i.Prime ∧ a i≤d^d) :
    ∃ T : Finset ℕ, T ⊆ S ∧ #S ≤ 2^(4*d) * #T ∧
      ∀ i ∈ T, ∀ j ∈ T, (a (i-1)).Coprime (a j) := by
  have ha {i : ℕ} (hi : i ∈ S) : 0 < a (i-1) :=
    (Nat.zero_le _).trans_lt (increasing (by have := (h i hi).1;omega : 0 < i-1))
  have hb {i : ℕ} (hi : i ∈ S) : 0 < a i :=
    (Nat.zero_le _).trans_lt (increasing (h i hi).2.1.pos)
  have hm (i : ℕ) (hi : i ∈ S) :
      #(a i).primeFactors + #(a (i-1)).primeFactors ≤ 4*d ∧
        Disjoint (a (i-1)).primeFactors (a i).primeFactors := by
    have hi' := h i hi
    have h₁ := support hd (hb hi) hi'.2.2
    have h₂ := support hd (ha hi) ((increasing.monotone (Nat.sub_le i 1)).trans hi'.2.2)
    refine ⟨by omega,(Nat.disjoint_primeFactors (ha hi).ne' (hb hi).ne').mpr ?_⟩
    rw [OMA.A211384.prime_increment i hi'.1 hi'.2.1,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  obtain ⟨T,ht,ht',hc⟩ := color S (fun i => (a i).primeFactors)
    (fun i => (a (i-1)).primeFactors) hm
  exact ⟨T,ht,ht',fun i hi j hj => (Nat.disjoint_primeFactors
    (ha (ht hi)).ne' (hb (ht hj)).ne').mp (hc i hi j hj)⟩

end A211384Color
