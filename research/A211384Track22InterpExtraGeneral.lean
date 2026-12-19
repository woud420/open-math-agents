import A211384Track22InterpExtraFive

/-!
# Every prime pair above three except five with seven or thirteen
-/
namespace A211384Rounding

variable {r s x n : Nat}

theorem Prior.interp_extra_general (h : Prior n) (hx : 1<x) (hr : IsPrime r) (hs : IsPrime s)
    (hg : 5≤r) (hl : r<s) (hh : r=5 → s≠7 ∧ s≠13) (hn : r*(s*x)≤n) :
    ExtraSquare r s x := by
  have ho := odd_prime_not_even hr (by omega)
  have ho' := odd_prime_not_even hs (by omega)
  by_cases hv : 32≤r
  · exact (interp_extra_large hv (by omega : r+2≤s)).sq h hx hn
  by_cases hd : r=7 ∧ s=13
  · obtain ⟨rfl,rfl⟩ := hd
    exact h.interp_extra_pass hx hn
  by_cases hf : r=5
  · subst r
    by_cases he : s=11
    · subst s
      exact h.interp_extra_fifty_five hx hn
    have ha : 17≤s := by
      have hi := hh rfl
      have ht : ¬3∣s := by intro he;have := hs.factors 3 he;omega
      omega
    exact (interp_extra_five hs ha).sq h hx (by decide) hl ho hn
  suffices ExtraStraight r s ∨ ExtraFold r s by
    rcases this with he|he
    · exact he.sq h hx hn
    exact he.sq h hx (by omega) hl ho hn
  have ha : s≠15 ∧ s≠21 := by
    have ht : ¬3∣s := by intro he;have := hs.factors 3 he;omega
    omega
  rcases interp_extra_small_prime hr hg (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · exact interp_extra_seven hs hl (by omega)
  · by_cases he : s=13
    · subst s
      exact .inr ⟨13,10,1,7,7,by decide⟩
    exact .inl (interp_extra_medium (u:=4) (v:=3) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by simp;omega) (by simp;omega))
  · exact interp_extra_thirteen hs hl
  · by_cases he : s=19
    · subst s
      exact .inr ⟨19,16,1,10,11,by decide⟩
    exact .inl (interp_extra_medium (u:=6) (v:=5) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by simp;omega) (by simp;omega))
  · exact .inl (interp_extra_medium (u:=7) (v:=5) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by simp;omega) (by simp;omega))
  · have ht : s≠25 := by intro he;subst s;have := hs.factors 5 ⟨5,rfl⟩;omega
    exact .inl (interp_extra_medium (u:=8) (v:=6) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by simp;omega) (by simp;omega))
  · by_cases he : s=31
    · subst s
      exact .inr ⟨31,28,1,16,17,by decide⟩
    have ht : s≠33 := by intro he;subst s;have := hs.factors 3 ⟨11,rfl⟩;omega
    exact .inl (interp_extra_medium (u:=10) (v:=8) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by simp;omega) (by simp;omega))
  exact .inl (interp_extra_medium (u:=11) (v:=8) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by simp;omega) (by simp;omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_extra_general
