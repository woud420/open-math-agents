import A211384Track22MixedDistance

/-!
# Rules for summing an ordered list of sevenfold quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem SevenSet.top (h : SevenSet x) (hd : Removed 7 x d) : 14*d+100≤x := by
  have ht := h.room hd
  obtain ⟨r,hr,hn,he⟩ := hd
  have := Nat.mul_le_mul_right d (h.big r ⟨hr,_,he⟩ hn)
  omega

theorem SevenSet.apart (h : SevenSet x) (hd : Removed 7 x d)
    (hy : Removed 7 x y) (hz : Removed 7 x z) (hi : d<y) (hj : y<z) :
    14*d+100≤y ∨ 14*y+100≤z := by
  obtain ⟨h₁,h₂⟩ := h.split hd hy hi
  obtain ⟨h₃,h₄⟩ := h.split hy hz hj
  obtain ⟨_,h₅⟩ := h.split hd hz (Nat.lt_trans hi hj)
  omega

structure SevenList (n b x : Nat) : Prop extends SevenSet x where
  band : OddBand n b (7*x)

theorem SevenList.low (h : SevenList n b x) (hd : Removed 7 x d ∨ d=x) :
    Q 2 d≤b ∧ Q 2 (7*d)≤b ∧ 14*d<n := by
  have hv : d∣x := hd.elim (fun e => e.dvd) (fun e => by rw [e];exact Nat.dvd_refl _)
  have ht : 1<d := by
    rcases hd with hd|rfl
    · have := h.room hd;omega
    obtain ⟨s,hs,_,_,_,_⟩ := h.spare 7 7 7
    exact Nat.lt_of_lt_of_le hs.prime.large (Nat.le_of_dvd h.pos hs.dvd)
  have he := h.band.inside (Nat.mul_dvd_mul_left 7 hv) (by omega)
  exact ⟨(he.cancel ht).2.2,he.low.2.2,by have := he.low.2.1;omega⟩

theorem SevenList.square (h : SevenList n b x) (hd : Removed 7 x d)
    (hy : Removed 7 x y ∨ y=x) (hl : 14*d+100≤y) :
    Q 7 d^2≤b^4*Q 7 y := by
  obtain ⟨hf,hg,hn⟩ := h.low hy
  exact h.band.before.fb_square (h.room hd) (by omega) hn (h.low (.inl hd)).1 hf hg

theorem SevenList.triple (h : SevenList n b x) (hd : Removed 7 x d)
    (hy : Removed 7 x y) (hz : Removed 7 x z) (ht : Removed 7 x t ∨ t=x)
    (hi : d<y) (hj : y<z) (hk : z<t) (hl : ¬14*y+100≤z) :
    Q 7 d^2*Q 7 y*Q 7 z≤b^14*Q 7 t := by
  have h₁ := (h.apart hd hy hz hi hj).resolve_right hl
  have h₂ : 14*z+100≤t := by
    rcases ht with ht|rfl
    · exact (h.apart hy hz ht hj hk).resolve_left hl
    exact h.top hz
  obtain ⟨h₃,h₄⟩ := h.split hy hz hj
  obtain ⟨hu,hv,hn⟩ := h.low ht
  obtain ⟨ha,hb,_⟩ := h.low (.inl hz)
  exact h.band.before.mixed_full (h.room hd) (by omega) h₃ (h₄.resolve_right hl) h₂ hn
    (h.low (.inl hd)).1 (h.low (.inl hy)).1 ha hb hu hv

end A211384Rounding
#print axioms A211384Rounding.SevenSet.top
#print axioms A211384Rounding.SevenSet.apart
#print axioms A211384Rounding.SevenList.square
#print axioms A211384Rounding.SevenList.triple
