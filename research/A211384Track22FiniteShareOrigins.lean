import A211384Track22FiniteShareAll
import A211384Track22PrimeChain

/-!
# Any two sources of the surviving primes must pay for the whole decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

structure ShareOrigins (x b r s i j u v : Nat) : Prop where
  first : IsPrime r
  second : IsPrime s
  different : r≠s
  left : r∣residual (Q 2 x) b
  right : s∣residual (Q 2 x) b
  few : ¬ThreeDistinct (residual (Q 2 x) b)
  source : SideSource 2 x r i u
  other : SideSource 2 x s j v

variable {l : List Nat}

theorem ShareOrigins.cover (h : ShareOrigins x b r s i j u v)
    (hd : ∃ d∈l, i∣d) (he : ∃ d∈l, j∣d) : TieSourceCover 2 x b l := by
  obtain ⟨d,hd,hi⟩ := hd
  obtain ⟨w,he,hj⟩ := he
  intro t ht ht'
  by_cases hr : r=t
  · subst t
    exact ⟨i,u,d,h.source,hi,hd⟩
  by_cases hs : s=t
  · subst t
    exact ⟨j,v,w,h.other,hj,he⟩
  exact False.elim (h.few ⟨r,s,t,h.first,h.second,ht,h.different,hr,hs,h.left,h.right,ht'⟩)

theorem ShareOrigins.different_deletions (h : ShareOrigins x b r s i j u v)
    (hg : TieGap n (2*x) c) (hh : Prior n) (hx : 6≤x) (hn : x≤n)
    (hc : ¬IsPrime x) (hu : a (x-1)<c*residual (Q 2 x) b)
    (hd : Removed 2 x d) (he : Removed 2 x w) (hi : i∣d) (hj : j∣w) :
    ShareMate x d w := by
  have hp : 0<x := by omega
  have hf := h.cover (l:=[d,w]) ⟨d,.head _,hi⟩ ⟨w,.tail _ (.head _),hj⟩
  have hv := hf.pay (by decide) hp (by simpa using And.intro hd.dvd he.dvd)
  rw [fee_cons,fee_cons,fee_nil,Nat.mul_one,Nat.mul_assoc] at hv
  rcases Nat.lt_trichotomy d w with ha|ha|ha
  · exact .inr (hg.double_loss hh hx hn hc hu he hd ha hv).symm
  · subst w
    have hl := h.cover (l:=[d]) ⟨d,.head _,hi⟩ ⟨d,.head _,hj⟩
    have ht := hg.must_cluster hh hx hn hc (l:=[d]) (by simpa) (by simp) hu
      (hl.pay (by decide) hp (by simpa using hd.dvd))
    simp [TieCluster] at ht
    omega
  rw [Nat.mul_left_comm] at hv
  exact .inl (hg.double_loss hh hx hn hc hu hd he ha hv)

theorem ShareOrigins.cost (h : ShareOrigins x b r s i j u v)
    (hx : 0<x) (hu : a (x-1)<c*residual (Q 2 x) b) :
    a (x-1)<c*(Q 2 i*Q 2 j) := by
  have hi : i∣x := ⟨u,h.source.base.trans (Nat.mul_comm ..)⟩
  have hj : j∣x := ⟨v,h.other.base.trans (Nat.mul_comm ..)⟩
  have hf := h.cover (l:=[i,j]) ⟨i,.head _,Nat.dvd_refl _⟩ ⟨j,.tail _ (.head _),Nat.dvd_refl _⟩
  have hv := hf.pay (by decide) hx (by simpa using And.intro hi hj)
  rw [fee_cons,fee_cons,fee_nil,Nat.mul_one] at hv
  have ht := (residual_spec (q_pos (by decide : 0<2) hx)).mpr hv
  exact Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ (Nat.le_of_dvd
    (Nat.mul_pos (q_pos (by decide) h.source.positive) (q_pos (by decide) h.other.positive)) ht))

end A211384Rounding
#print axioms A211384Rounding.ShareOrigins.cover
#print axioms A211384Rounding.ShareOrigins.different_deletions
#print axioms A211384Rounding.ShareOrigins.cost
