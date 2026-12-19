import A211384Track22FourBoundMixedEnd

/-!
# Square and triple estimates on every ordered deletion list
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem ThirteenTrial.low (h : ThirteenTrial n b x w) (hd : Removed 13 x d ∨ d=x) :
    Q 2 d≤b ∧ Q 2 (13*d)≤b ∧ 26*d<n := by
  have hv : d∣x := hd.elim (fun e => e.dvd) (fun e => by rw [e];exact Nat.dvd_refl _)
  have ht : 1<d := by
    rcases hd with hd|rfl
    · have := h.room hd;omega
    obtain ⟨s,hs,_,_,_,_⟩ := h.spare 13 13 13
    exact Nat.lt_of_lt_of_le hs.prime.large (Nat.le_of_dvd h.pos hs.dvd)
  have he := h.band.inside (Nat.mul_dvd_mul_left 13 hv) (by omega)
  exact ⟨(he.cancel ht).2.2,he.low.2.2,by have := he.low.2.1;omega⟩

theorem ThirteenTrial.square (h : ThirteenTrial n b x w) (hd : Removed 13 x d)
    (hy : Removed 13 x y ∨ y=x) (hl : 26*d+100≤y) :
    Q 13 d^2≤b^5*Q 13 y := by
  obtain ⟨hf,hg,hn⟩ := h.low hy
  exact h.band.before.fb_thirteen_full (h.room hd) (by omega) hn (h.low (.inl hd)).1 hf hg

theorem ThirteenTrial.triple (h : ThirteenTrial n b x w) (hd : Removed 13 x d)
    (hy : Removed 13 x y) (hz : Removed 13 x z) (ht : Removed 13 x t ∨ t=x)
    (hi : d<y) (hj : y<z) (hk : z<t) (hl : ¬26*y+100≤z) :
    Q 13 d^2*Q 13 y*Q 13 z≤b^17*Q 13 t := by
  have h₁ := (h.adjacent hd hy hz hi hj).resolve_right hl
  have h₂ : 26*z+100≤t := by
    rcases ht with ht|rfl
    · exact (h.adjacent hy hz ht hj hk).resolve_left hl
    exact h.top hz
  obtain ⟨h₃,h₄⟩ := h.split hy hz hj
  obtain ⟨hu,hv,hn⟩ := h.low ht
  obtain ⟨ha,hb,_⟩ := h.low (.inl hz)
  have he : 6*y≤z ∨ 78*z≤t := by
    rcases ht with ht|rfl
    · exact h.next hy hz ht hj hk h₂
    exact h.final hy hz hj
  exact h.band.before.fb_mixed_near (h.room hd) (by omega) h₃ (h₄.resolve_right hl) h₂ hn he
    (h.low (.inl hd)).1 (h.low (.inl hy)).1 ha (h.low (.inl hy)).2.1 hb hu hv

end A211384Rounding
#print axioms A211384Rounding.ThirteenTrial.low
#print axioms A211384Rounding.ThirteenTrial.square
#print axioms A211384Rounding.ThirteenTrial.triple
