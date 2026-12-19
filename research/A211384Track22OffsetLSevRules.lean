import A211384Track22OffsetLSevTransfer

/-!
# Square and triple costs for the ordered deletion list at seventeen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem SeventeenTrial.low (h : SeventeenTrial n b x w) (hd : Removed 17 x d ∨ d=x) :
    Q 2 d≤b ∧ Q 2 (17*d)≤b ∧ 34*d<n := by
  have hv : d∣x := hd.elim (fun e => e.dvd) (fun e => by rw [e];exact Nat.dvd_refl _)
  have ht : 1<d := by
    rcases hd with hd|rfl
    · have := h.room hd;omega
    obtain ⟨s,hs,_,_,_,_⟩ := h.spare 17 17 17
    exact Nat.lt_of_lt_of_le hs.prime.large (Nat.le_of_dvd h.pos hs.dvd)
  have he := h.band.inside (Nat.mul_dvd_mul_left 17 hv) (by omega)
  exact ⟨(he.cancel ht).2.2,he.low.2.2,by have := he.low.2.1;omega⟩

theorem SeventeenTrial.square (h : SeventeenTrial n b x w) (hd : Removed 17 x d)
    (hy : Removed 17 x y ∨ y=x) (hl : 34*d+100≤y) :
    Q 17 d^2≤b^9*Q 17 y := by
  obtain ⟨hf,hg,hn⟩ := h.low hy
  have h₁₆ : OffFivePlan 17 0 3 := ⟨.inl rfl,by decide,by decide,by omega,by omega⟩
  exact h.band.before.off_five_square (by decide) h₁₆ (h.room hd) (by omega) (by omega)
    (h.low (.inl hd)).1 (h.low (.inl hd)).2.1 hf hg

theorem SeventeenTrial.triple (h : SeventeenTrial n b x w) (hd : Removed 17 x d)
    (hy : Removed 17 x y) (hz : Removed 17 x z) (ht : Removed 17 x t ∨ t=x)
    (hi : d<y) (hj : y<z) (hk : z<t) (hl : ¬34*y+100≤z) :
    Q 17 d^2*Q 17 y*Q 17 z≤b^20*Q 17 t := by
  have h₁ := (h.adjacent hd hy hz hi hj).resolve_right hl
  have h₂ : 34*z+100≤t := by
    rcases ht with ht|rfl
    · exact (h.adjacent hy hz ht hj hk).resolve_left hl
    exact h.top hz
  obtain ⟨h₃,h₄⟩ := h.split hy hz hj
  obtain ⟨hu,hv,hn⟩ := h.low ht
  obtain ⟨ha,hb,_⟩ := h.low (.inl hz)
  exact h.band.before.off_sev_transfer (h.room hd) (by omega) h₃ (h₄.resolve_right hl) h₂ hn
    (h.low (.inl hd)).1 (h.low (.inl hy)).1 ha (h.low (.inl hy)).2.1 hb hu hv

end A211384Rounding
#print axioms A211384Rounding.SeventeenTrial.low
#print axioms A211384Rounding.SeventeenTrial.square
#print axioms A211384Rounding.SeventeenTrial.triple
