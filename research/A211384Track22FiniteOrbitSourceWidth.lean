import A211384Track22FiniteOrbitSourcePiece

/-!
# Many incomparable earlier multipliers over a common divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_source_width (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (hx : 0<x) (hn : z≤2^n) (hb : Nat.lcmUpto b^n≤a (z-1)^(i-2))
    (L : Finset Nat)
    (hl : ∀ r∈L,1<r ∧ ∃ d,1<d ∧ 24*i*d≤q ∧ z=d*(r*x))
    (hc : ∀ r∈L,∀ s∈L,r≠s → Nat.Coprime r s)
    (ht : t<L.card) : OriginWide q z b t := by
  have h₁ (r : Nat) (hr : r∈L) :
      ∃ u, u∣r*x ∧ ¬u∣x ∧ CornerIndex z u ∧ b<multiplier (q*u) ∧ ¬a (q*u)∣a z := by
    obtain ⟨hr',d,hd,he,hz'⟩ := hl r hr
    have hy := Nat.mul_pos (by omega : 0<r) hx
    have hu : r*x∣z := ⟨d,hz'.trans (Nat.mul_comm ..)⟩
    have hw' : r*x<z := by rw [hz'];exact lt_index hd hy
    have ha := h.orbit_source_edge hz hs hf hh hi hp hq hw (by omega) he hr' hz'
    obtain ⟨u,h₁,h₂,h₃,h₄⟩ := orbit_source_force h.pair.right hx hy hu
      (lt_of_lt_of_le hw' hn) (Nat.lcmUpto_pos b) (lt_of_le_of_lt hb ha)
    have h₅ := Nat.le_of_dvd hy h₂
    exact ⟨u,h₂,h₃,(orbit_source_piece h.pair.right (by omega) hu h₁ h₂ h₄).resolve_right
      (by omega)⟩
  choose! g hg using h₁
  have h₂ (r : Nat) (hr : r∈L) (s : Nat) (hs : s∈L) (hne : r≠s) : ¬g r∣g s :=
    orbit_source_apart (hc r hr s hs hne) (hg r hr).1 (hg s hs).1 (hg r hr).2.1
  have h₃ : Set.InjOn g ↑L := fun r hr s hs he=>of_not_not fun hne=>
    h₂ r hr s hs hne (dvd_of_eq he)
  refine ⟨L.image g,by rwa [Finset.card_image_of_injOn h₃],?_,?_⟩
  · intro u hu
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
    exact (hg r hr).2.2
  intro u hu v hv hne
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨s,hs',rfl⟩ := Finset.mem_image.mp hv
  exact h₂ r hr s hs' (fun he=>hne (congrArg g he))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_source_width
