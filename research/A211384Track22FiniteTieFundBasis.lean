import A211384Track22FiniteTieFundCover

/-!
# Choosing a minimal family of prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

structure TieBasis (p x b : Nat) (l : List Nat) : Prop where
  sorted : l.Pairwise (· < ·)
  deleted : ∀ d∈l, Removed p x d
  cover : TieSourceCover p x b l
  least : ∀ m : List Nat, m.Pairwise (· < ·) →
    (∀ d∈m, Removed p x d) → TieSourceCover p x b m → l.length≤m.length

theorem tie_basis_exists (hp : IsPrime p) (hx : 0<x) (hm : a (p*x)=modulus (p*x)) (b : Nat) :
    ∃ l : List Nat, TieBasis p x b l := by
  let R := fun k => ∃ l : List Nat, l.length=k ∧ l.Pairwise (· < ·) ∧
    (∀ d∈l, Removed p x d) ∧ TieSourceCover p x b l
  obtain ⟨l,ho,hl⟩ := removals (p:=p) hx
  have he : ∃ k, R k := by
    refine ⟨l.length,l,rfl,ho,fun d h=>(hl d).mp h,?_⟩
    intro t ht hd
    obtain ⟨i,u,hs⟩ := side_source hp hx hm ht (Nat.dvd_trans hd (residual_dvd ..))
    obtain ⟨r,d,_,_,_,hh,hi⟩ := hs.tie_removed
    exact ⟨i,u,d,hs,hi,(hl d).mpr hh⟩
  obtain ⟨_,⟨m,rfl,h₁,h₂,h₃⟩,h₄⟩ := least_of_exists he
  exact ⟨m,h₁,h₂,h₃,fun w hw hv hc=>Nat.le_of_not_lt (fun hh=>
    h₄ _ hh ⟨w,rfl,hw,hv,hc⟩)⟩

theorem tie_filter_short (hd : d∈l) : (l.filter (· != d)).length<l.length := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    by_cases he : i=d
    · subst i
      simp only [List.filter_cons,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le ..)
    have hv := ih ((List.mem_cons.mp hd).resolve_left (Ne.symm he))
    rw [List.filter_cons,if_pos (by simp [he]),List.length_cons,List.length_cons]
    omega

structure TieExclusive (p x b d t : Nat) (l : List Nat) : Prop where
  prime : IsPrime t
  unpaid : t∣residual (Q p x) b
  source : ∃ i u, SideSource p x t i u ∧ i∣d
  unique : ∀ j∈l, ∀ i u, SideSource p x t i u → i∣j → j=d

theorem TieBasis.exclusive (h : TieBasis p x b l) (hd : d∈l) :
    ∃ t, TieExclusive p x b d t l := by
  have hh : ¬TieSourceCover p x b (l.filter (· != d)) := by
    intro hc
    exact Nat.not_lt_of_le (h.least _ (h.sorted.filter _) (fun j hj=>
      h.deleted j (List.mem_filter.mp hj).1) hc) (tie_filter_short hd)
  unfold TieSourceCover at hh
  push Not at hh
  obtain ⟨t,ht,hv,he⟩ := hh
  have hu : ∀ j∈l, ∀ i u, SideSource p x t i u → i∣j → j=d := by
    intro j hj i u hs hi
    by_contra! hv
    exact he i u j hs hi (List.mem_filter.mpr ⟨hj,by simp [hv]⟩)
  obtain ⟨i,u,j,hs,hi,hj⟩ := h.cover t ht hv
  exact ⟨t,ht,hv,⟨i,u,hs,by rwa [←hu j hj i u hs hi]⟩,hu⟩

end A211384Rounding
#print axioms A211384Rounding.tie_basis_exists
#print axioms A211384Rounding.tie_filter_short
#print axioms A211384Rounding.TieBasis.exclusive
