import A211384Track22FiniteShareSingle

/-!
# Every prime deletion outside the exceptional pair leaves two primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ShareSplit (x : Nat) :=
  ∃ r s, IsPrime r ∧ IsPrime s ∧ r≠s ∧ r∣x ∧ s∣x

def ShareMate (x d i : Nat) :=
  (x=3*d ∧ x=5*i) ∨ (x=5*d ∧ x=3*i)

theorem TieGap.forced_mate (h : TieGap n (2*x) c) (hh : Prior n)
    (hx : 6≤x) (hn : x≤n) (hc : ¬IsPrime x) (hu : a (x-1)<c*residual (Q 2 x) b)
    (hd : Removed 2 x d) (he : ¬ShareSplit (residual (Q 2 x) (Q 2 d*b)))
    (ht : IsPrime t) (hv : t∣residual (Q 2 x) (Q 2 d*b)) (hs : SideSource 2 x t u v)
    (hi : Removed 2 x i) (hw : u∣i) : ShareMate x d i := by
  have h₁ : TieSourceCover 2 x (Q 2 d*b) [i] := by
    intro s hr hs'
    have hst : t=s := by
      by_contra hne
      exact he ⟨t,s,ht,hr,hne,hv,hs'⟩
    subst s
    exact ⟨u,v,i,hs,hw,.head _⟩
  have h₂ := h₁.pay (by decide) (by omega) (by simpa using hi.dvd)
  rw [fee_cons,fee_nil,Nat.mul_one] at h₂
  have h₃ : i≠d := by
    rintro rfl
    exact hs.tie_missing (by decide) ht hd.dvd hv hw
  rcases Nat.lt_or_gt_of_ne h₃ with h₄|h₄
  · exact Or.inl (h.double_loss hh hx hn hc hu hd hi h₄ h₂)
  rw [Nat.mul_left_comm] at h₂
  exact Or.inr (h.double_loss hh hx hn hc hu hi hd h₄ h₂).symm

theorem TieGap.forced_split (h : TieGap n (2*x) c) (hh : Prior n)
    (hx : 6≤x) (hn : x≤n) (hc : ¬IsPrime x) (hu : a (x-1)<c*residual (Q 2 x) b)
    (hm : a (2*x)=modulus (2*x)) (hd : Removed 2 x d) (h₁ : x≠3*d) (h₂ : x≠5*d) :
    ShareSplit (residual (Q 2 x) (Q 2 d*b)) := by
  by_contra he
  obtain ⟨t,ht,hv⟩ := prime_factor (h.single_loss hh hx hn hc hu hd)
  obtain ⟨u,v,hs⟩ := side_source twoPrime (by omega) hm ht (Nat.dvd_trans hv (residual_dvd ..))
  obtain ⟨_,i,_,_,_,hi,hw⟩ := hs.tie_removed
  rcases h.forced_mate hh hx hn hc hu hd he ht hv hs hi hw with h₃|h₃
  · exact h₁ h₃.1
  exact h₂ h₃.1

end A211384Rounding
#print axioms A211384Rounding.TieGap.forced_mate
#print axioms A211384Rounding.TieGap.forced_split
