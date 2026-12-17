import A211384Dyn19AllCover

/-!
# The cofactor inequality for all odd primes on opposite sides

Let p<q divide two adjacent indices ending at a bad step. Write
the corresponding cofactors as k,l and the two term quotients as U,V.
In either orientation U−V≥k−l. This closes all 44 cases remaining in
A211384GlobalDeficit.
-/
namespace A211384Dyn19.Uniform
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Adjacent
open A211384GreedyTable.Fifth
set_option maxHeartbeats 4000000
variable {p q n k l m u b c C X Y d t U V : ℕ}

private theorem forward_small {g : ℕ} (h : (g,d,t)∈forwardList) :
    5≤d ∧ d≤29 := by
  have ht : ∀ a ∈ forwardList, 5≤a.2.1 ∧ a.2.1≤29 := by decide +kernel
  exact ht _ h

private theorem reverse_small {g : ℕ} (h : (g,d,t)∈reverseList) :
    (d=3 ∧ t=2) ∨ (5≤d ∧ d≤29) := by
  have ht : ∀ a ∈ reverseList, (a.2.1=3 ∧ a.2.2=2) ∨ (5≤a.2.1 ∧ a.2.1≤29) := by decide +kernel
  exact ht _ h

private theorem separate (hp : 3≤p) (ho : p<q) (hp' : p.Prime) (hq' : q.Prime) :
    p+2≤q := by
  have := hp'.eq_two_or_odd.resolve_left (by omega)
  have := hq'.eq_two_or_odd.resolve_left (by omega)
  omega

theorem forward (hp : 3≤p) (ho : p<q) (hp' : p.Prime) (hq' : q.Prime)
    (hu : Bad n) (he : Width)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hn : n=k*p) (hn' : n-1=l*q) :
    V+(k-l)≤U := by
  by_contra! h
  have ht := hu.1
  have hc := forward_deficit hp ho hp' hq' hu ha hb hn hn' h
  obtain ⟨hd,hd'⟩ := forward_small hc
  have hh : Pair n p q k l U V :=
    ⟨hu,he,hp',hq',hp,separate hp ho hp' hq',by omega,by omega,by omega,
      by omega,by omega,.inl ⟨ha,hb⟩⟩
  exact h.not_ge (hh.five hd hd')

theorem reverse (hp : 3≤p) (ho : p<q) (hp' : p.Prime) (hq' : q.Prime)
    (hu : Bad n) (he : Width)
    (ha : a (n-1)=a p*U) (hb : a n=a q*V) (hn : n-1=k*p) (hn' : n=l*q) :
    V+(k-l)≤U := by
  by_contra! h
  have ht := hu.1
  have hc := reverse_deficit hp ho hp' hq' hu ha hb hn hn' h
  have hh : Pair n p q k l U V :=
    ⟨hu,he,hp',hq',hp,separate hp ho hp' hq',by omega,by omega,by omega,
      by omega,by omega,.inr ⟨ha,hb⟩⟩
  rcases reverse_small hc with ⟨hd,hv⟩|⟨hd,hd'⟩
  · rw [show U=V+2 by omega] at hh ha
    rw [show k=l+3 by omega] at hh hn
    exact (show Reverse n p q l V from ⟨hh,hn',hn,hb,ha⟩).impossible
  exact h.not_ge (hh.five hd hd')

end A211384Dyn19.Uniform
#print axioms A211384Dyn19.Uniform.forward
#print axioms A211384Dyn19.Uniform.reverse
