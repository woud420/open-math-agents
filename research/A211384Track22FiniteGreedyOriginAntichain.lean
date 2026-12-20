import A211384Track22FiniteGreedyOriginExclusive

/-!
# Distinct primes paid at pairwise incomparable greedy terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem OriginExclusive.prime (h : OriginExclusive p q z d b i t u l) :
    IsPrime t ∧ t∣originBid p q z d i l := by
  obtain ⟨v,w,hu,_,hd,_⟩ := h
  exact ⟨hu.1,Nat.dvd_trans (dvd_pow_self t hu.2.1.ne') hd⟩

theorem OriginExclusive.incomparable (h : OriginExclusive p q z d b i t u l)
    (h' : OriginExclusive p q z d b j s v l)
    (hj : j∈l) (hn : j≠i) : ¬u∣v := by
  obtain ⟨_,_,_,_,_,hu⟩ := h
  obtain ⟨_,_,hv,_⟩ := h'
  exact fun hh=>(hu j hj hn).1 (Nat.dvd_trans hh hv.2.2.2.2.1)

def OriginAntichain (p q z d b k m : Nat) :=
  ∃ l : Finset Nat,OriginFamily p q z d k m l ∧ l.Nonempty ∧
  ∃ f g : Nat→Nat,Set.InjOn f ↑l ∧ (∀ i∈l,∀ j∈l,i≠j → ¬g i∣g j) ∧
    ∀ i∈l,OriginExclusive p q z d b i (f i) (g i) l ∧
      k*originReturn p q z i l<originBid p q z d i l ∧
      k*Nat.gcd (originFoot p q z i) (originBill p q z d i l) <
        originTop p q z i*originRepeat p q z i l

theorem OriginFamily.antichain (h : OriginFamily p q z (originExpenses p q z c) k m l)
    (hh : Peak p q z) (hc : ¬Nat.Prime z) (ha : a (q*z)=modulus (q*z))
    (hg : JointScale p q z r b) (hk : Nat.lcmUpto b^(jointLimit z r+1)≤k) :
    OriginAntichain p q z (originExpenses p q z c) b k m := by
  have hp := hh.pair.left
  have hq := hh.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hh.base
  have hb := hg.2.2.2.2.2.2
  have he : ∀ i∈l,∃ t u, OriginExclusive p q z (originExpenses p q z c) b i t u l := by
    intro i hi
    obtain ⟨u,v,t,w,hu,hv,hh',ht,hw,hw',hd,_⟩ := h.above hp hq hh.base ha hg hk hi
    obtain ⟨x,y,hx⟩ := origin_anchor hp hq hz' hu hv hh' ht hw hb hw' hd
    exact ⟨t,x,hx.exclusive h hp' hq' hz' (by omega) hi⟩
  choose! f g hf using he
  refine ⟨l,h,h.nonempty,f,g,?_,fun i hi j hj hn=>(hf i hi).incomparable (hf j hj) hj hn.symm,
    fun i hi=>⟨hf i hi,h.bid hp' hq' hz' hi,h.collision hh (fun hh=>hc (prime_iff.mp hh)) hi⟩⟩
  intro i hi j hj heq
  by_contra hn
  obtain ⟨ht,h₁⟩ := (hf i hi).prime
  have h₂ := (hf j hj).prime.2
  rw [←heq] at h₂
  have h₃ := Nat.dvd_gcd h₁ h₂
  rw [show Nat.gcd _ _=1 from h.private_separate hp' hq' hz' hi hj hn] at h₃
  exact (Nat.ne_of_gt ht.large) (Nat.eq_one_of_dvd_one h₃)

end A211384Rounding
#print axioms A211384Rounding.OriginExclusive.prime
#print axioms A211384Rounding.OriginExclusive.incomparable
#print axioms A211384Rounding.OriginFamily.antichain
