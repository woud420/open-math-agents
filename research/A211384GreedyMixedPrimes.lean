import A211384GreedyMixedSquare

/-!
# Prime factorizations and squarefree minimal indices
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


def pack (l : List ℕ) : Links := l.map (fun p => (p,p-1))
def primeLinks (n : ℕ) := pack n.primeFactorsList

theorem index_primeLinks {n : ℕ} (hn : n≠0) : index (primeLinks n)=n := by
  simpa [index,primeLinks,pack,List.map_map,Function.comp_def] using Nat.prod_primeFactorsList hn

theorem primeLinks_mem {n p : ℕ} (hn : n≠0) (hp : p.Prime) (hd : p∣n) :
    (p,p-1)∈primeLinks n :=
  List.mem_map.mpr ⟨p,(Nat.mem_primeFactorsList hn).mpr ⟨hp,hd⟩,rfl⟩

theorem primeLinks_pair {n p q : ℕ} (hn : n≠0) (hp : p.Prime) (hq : q.Prime)
    (hd : q*p∣n) : (primeLinks n).Perm (primeLinks (n/(q*p))++[(q,q-1),(p,p-1)]) := by
  have h₀ : n/(q*p)≠0 := by
    intro h
    have := Nat.div_mul_cancel hd
    rw [h,zero_mul] at this
    exact hn this.symm
  have h₁ : ((n/(q*p)).primeFactorsList++[q,p]).prod=n := by
    simp only [List.prod_append,Nat.prod_primeFactorsList h₀,List.prod_cons,List.prod_nil,mul_one]
    exact Nat.div_mul_cancel hd
  have h₂ := Nat.primeFactorsList_unique h₁ (by
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · exact Nat.prime_of_mem_primeFactorsList h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> assumption)
  simpa only [primeLinks,pack,List.map_append,List.map_cons,List.map_nil] using
    h₂.symm.map (fun p => (p,p-1))

theorem short_odd {n b : ℕ} (hu : Bad n) (hb : b∣a (n-1))
    (hs : Linked n (primeLinks n)) (hc : Common b (primeLinks n))
    (hz : surplus (primeLinks n)≤b) : ¬2∣n := by
  have hn : n≠0 := by have := hu.1;omega
  intro h
  have := (short_product hu hb hs (index_primeLinks hn) hc hz).2.1 _
    (primeLinks_mem hn Nat.prime_two h)
  exact (by decide : a 2≠a (2-1)+1) this.2

theorem short_squarefree {n b : ℕ} (hu : Bad n) (hb : b∣a (n-1))
    (hs : Linked n (primeLinks n)) (hc : Common b (primeLinks n))
    (hz : surplus (primeLinks n)≤b) (hm : ¬Earlier n) :
    Squarefree n ∨ ∃ p, p.Prime ∧ n=p*p ∧ a n=a p*a p := by
  have hn : 0<n := by have := hu.1;omega
  by_cases h : Squarefree n
  · exact Or.inl h
  right
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p,hp,hd⟩ := h
  have h₀ := primeLinks_pair hn.ne' hp hp hd
  have h₁ := index_primeLinks hn.ne'
  have h₂ := Nat.le_of_dvd hn hd
  have h₃ : n=p*p := by
    by_contra! h
    exact hm (mixed_square hu hb hs h₁ hc hz h₀ hp (by omega)).2
  have h₄ := (short_product hu hb hs h₁ hc hz).2.2 _ _ h₀
  simp only [base,index,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h₄
  have h₅ := (short_product hu hb hs h₁ hc hz).2.1 _ (primeLinks_mem hn.ne' hp
    ((dvd_mul_right p p).trans hd))
  refine ⟨p,hp,h₃,?_⟩
  rw [h₃,←h₄]
  exact congrArg₂ (·*·) h₅.2.symm h₅.2.symm

#print axioms short_odd
#print axioms short_squarefree
end A211384Greedy
