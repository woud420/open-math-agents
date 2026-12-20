import A211384Track22FiniteSpanGridLocalized

/-!
# Pay every moderately sized odd deletion with a common factor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i z B : Nat}

theorem Peak.span_localized_width (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*(B^spanGridDepth z)^4≤q)
    (hb : 1<B) (hx : x∣z) :
    spanWidth (spanLocalized x B)<spanGridDepth z := by
  have hy := Nat.dvd_trans (span_localized_dvd x B).1 hx
  have ho := span_localized_odd (Nat.pos_of_dvd_of_pos hx (by omega : 0<z)) B
  have h₀ := Nat.le_trans (h.span_localized hz hs hf hh hd hq hb hx)
    (Nat.le_self_pow (by decide : 2≠0) _)
  have ht : 0<spanGridDepth z := by unfold spanGridDepth;omega
  have hh' := h.span_grid_odd hz hs hf hh hd hq (Nat.le_trans hb (Nat.le_self_pow ht.ne' _))
  have h₁ : (spanLocalized x B).divisors ⊆ insert 1 (spanSmall z (B^spanGridDepth z)) := by
    intro d hd
    obtain ⟨hd,hen⟩ := Nat.mem_divisors.mp hd
    have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero hen) hd
    have hu := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hen)
    by_cases he : d=1
    · exact Finset.mem_insert.mpr (.inl he)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by omega,fun h=>ho (Nat.dvd_trans h hd),Nat.dvd_trans hd hy⟩))
  have h₂ := Nat.le_trans (Finset.card_le_card h₁) (Finset.card_insert_le ..)
  have h₃ := span_grid_depth z
  have hl := Nat.pos_of_dvd_of_pos hy (by omega : 0<z)
  have hv : (spanLocalized x B).divisors.card ≠ 0 := (Finset.card_pos.mpr
    (show (spanLocalized x B).divisors.Nonempty from ⟨_,Nat.mem_divisors_self _ hl.ne'⟩)).ne'
  exact Nat.lt_of_not_ge fun he=>by
    have := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) he) (Nat.log2_self_le hv)
    omega

def spanLocalizedCut (p x B t : Nat) := spanNarrowCut p x (spanLocalized x B) t
def spanBound (p z t : Nat) := (2*p+1)^(4*(t+1)*spanGridDepth z)

theorem span_localized_cut_pos (hp : 0<p) (hx : 0<x) (B t : Nat) :
    0<spanLocalizedCut p x B t :=
  span_narrow_cut_pos hp hx (span_localized_dvd ..).1 _

theorem Prior.span_localized_cut (h : Prior n) (hp : IsPrime p) (hx : 1<x)
    (hs : SmallFour (p*x)) (hn : x≤n) (B t : Nat) :
    spanLocalizedCut p x B t^t≤a (x-1) := by
  rcases h.span_narrow_cut hp (Nat.zero_lt_of_lt hx)
    (span_localized_dvd x B).1 hs hn t with he|he
  · exact he
  unfold spanLocalizedCut spanNarrowCut
  rw [he]
  simpa [spanLength,tieRoot] using (show 1≤a (x-1) from positive (by omega : 0<x-1))

theorem Peak.span_localized_fresh (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*(B^spanGridDepth z)^4≤q)
    (hb : 1<B) (hx : x∣z)
    (hp : 0<p) (ht : 0<t)
    (hi : i∈tieSupply p x (spanLocalizedCut p x B t*a x))
    (he : d∣x/i) (ho : ¬2∣d) (hl : d≤B) :
    d<spanBound p z t := by
  have hu := Nat.pos_of_dvd_of_pos hx (by omega : 0<z)
  obtain ⟨_,_,hi,hv⟩ := tie_supply_iff.mp hi
  have hg := span_localized_contains (Nat.dvd_trans he (Nat.div_dvd_of_dvd hi)) ho hl
  apply Nat.lt_of_le_of_lt (span_narrow_cut_fresh hp hu (span_localized_dvd ..).1 ht hi hv hg he)
  apply Nat.pow_lt_pow_right (by omega)
  exact Nat.mul_lt_mul_of_pos_left (h.span_localized_width hz hs hf hh hd hq hb hx)
    (by positivity)

end A211384Rounding
#print axioms A211384Rounding.Peak.span_localized_width
#print axioms A211384Rounding.Prior.span_localized_cut
#print axioms A211384Rounding.Peak.span_localized_fresh
