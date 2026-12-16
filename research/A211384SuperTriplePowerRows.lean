import A211384SuperTripleDenominator

/-!
# Common row type and common gcd choice on arbitrarily many bases
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
namespace Sampling
variable {E L K : ℕ}
open Finset

private theorem select_rows {P : ℕ → Prop} {F : Kind → ℕ → Prop}
    (h : Group (3*K) P) (hf : ∀ t, P t → ∃ i, F i t) :
    ∃ i, Group K (F i) := by
  classical
  obtain ⟨s,hs,ht⟩ := h
  by_cases hh : K ≤ (s.filter (F .first)).card
  · exact ⟨.first,_,hh,fun _ hx => (mem_filter.mp hx).2⟩
  let u := s.filter (fun t => ¬F .first t)
  by_cases hh' : K ≤ (u.filter (F .second)).card
  · exact ⟨.second,_,hh',fun _ hx => (mem_filter.mp hx).2⟩
  refine ⟨.common,u.filter (fun t => ¬F .second t),?_,?_⟩
  · have h₁ : (s.filter (F .first)).card + u.card = s.card :=
      card_filter_add_card_filter_not _
    have h₂ := card_filter_add_card_filter_not (s:=u) (F .second)
    omega
  intro t h₀
  obtain ⟨h₀,h₁⟩ := mem_filter.mp h₀
  obtain ⟨h₀,h₂⟩ := mem_filter.mp h₀
  obtain ⟨i,hi⟩ := hf t (ht _ h₀)
  cases i with
  | first => exact (h₂ hi).elim
  | second => exact (h₁ hi).elim
  | common => exact hi

structure LargeSquare (d E L : ℕ) : Prop where
  loss : Loss 3 3 E d
  size : E < squareDenom d
  large : largePrimePower L (squareDenom d)

def PowerRows (q r E B L K : ℕ) : Prop :=
  Group K (fun t => t.Prime ∧ 3<t ∧ q≤3*t ∧ 8*t≤3*q ∧ LargeSquare (t*r) E L) ∨
  ∃ i,
    Group K (fun t => t.Prime ∧ 3<t ∧ q≤3*t ∧ 8*t≤3*q ∧ LargeAt i t r B L) ∨
    Group K (fun s => Rough L s ∧ ¬2∣s ∧ Nat.Prime (2*s+1) ∧
      3*r≤4*s ∧ 2*s+1<2*r ∧ LargeAt i q s B L) ∨
    Group K (fun u => u.Prime ∧ 3*r≤2*u ∧ u<2*r ∧ LargeAt i q u B L)

theorem power_rows (hq : 3≤q) (hr : q≤r) (hL : L.factorial^3≤B) (hE : L.factorial≤E)
    (h : ScaledAnswers q r E B L (3*K)) : PowerRows q r E B L K := by
  rcases h with ⟨s,hs,ht⟩|h|h|h
  · refine .inl ⟨s,by omega,fun t h₀ => ?_⟩
    obtain ⟨hp,ht₀,ht₁,ht₂,he⟩ := ht t h₀
    have hd := square_large (Nat.mul_pos hp.pos (by omega : 0<r)) he
    exact ⟨hp,ht₀,ht₁,ht₂,he,hd,large_factor (hE.trans_lt hd)⟩
  · have hc := select_rows (F:=fun i t => t.Prime ∧ 3<t ∧ q≤3*t ∧
        8*t≤3*q ∧ LargeAt i t r B L) h (by
      rintro t ⟨hp,ht₀,ht₁,ht₂,he⟩
      obtain ⟨i,hi⟩ := component_large hp.one_lt (by omega : 1<r) hL he
      exact ⟨i,hp,ht₀,ht₁,ht₂,hi⟩)
    obtain ⟨i,hi⟩ := hc
    exact .inr ⟨i,.inl hi⟩
  · have hc := select_rows (F:=fun i s => Rough L s ∧ ¬2∣s ∧ Nat.Prime (2*s+1) ∧
        3*r≤4*s ∧ 2*s+1<2*r ∧ LargeAt i q s B L) h (by
      rintro s ⟨ht,ho,hp,hs₀,hs₁,he⟩
      obtain ⟨i,hi⟩ := component_large (by omega : 1<q) (by omega : 1<s) hL he
      exact ⟨i,ht,ho,hp,hs₀,hs₁,hi⟩)
    obtain ⟨i,hi⟩ := hc
    exact .inr ⟨i,.inr (.inl hi)⟩
  have hc := select_rows (F:=fun i u => u.Prime ∧ 3*r≤2*u ∧ u<2*r ∧ LargeAt i q u B L)
    h (by
      rintro u ⟨hp,hu₀,hu₁,he⟩
      obtain ⟨i,hi⟩ := component_large (by omega : 1<q) hp.one_lt hL he
      exact ⟨i,hp,hu₀,hu₁,hi⟩)
  obtain ⟨i,hi⟩ := hc
  exact .inr ⟨i,.inr (.inr hi)⟩

theorem powers (hK : 0<K) (L C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r E B, q≤r → L.factorial^3≤B → L.factorial≤E →
      E*B^3*Q 4 (q*r)^2 ≤ C*(Q 2 q*Q 2 r)^2 → PowerRows q r E B L K := by
  filter_upwards [relative (by omega : 0<3*K) L C,eventually_ge_atTop 3]
    with q h hq r E B ho hL hE ha
  exact power_rows hq ho hL hE (h r E B ho ha)

theorem powers_at_drop (hK : 0<K) (L C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r E B, q≤r → q.Prime → r.Prime →
      Q 2 (2*q*r)=2 → 2 < Q 2 (2*q*r-1) →
      L.factorial^3≤B → L.factorial≤E →
      E*B^3 ≤ C*deficit q r^2 → PowerRows q r E B L K := by
  filter_upwards [relative_at_drop (by omega : 0<3*K) L C,eventually_ge_atTop 3]
    with q h hq₀ r E B ho hq hr hv hw hL hE ha
  exact power_rows hq₀ ho hL hE (h r E B ho hq hr hv hw ha)

theorem scaled_powers_at_drop (hK : 0<K) (L N : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r, q≤r → q.Prime → r.Prime →
      Q 2 (2*q*r)=2 → 2 < Q 2 (2*q*r-1) →
      let B := max N (L.factorial^3) * (deficit q r).sqrt
      PowerRows q r B B L K := by
  let W := max N (L.factorial^3)
  filter_upwards [powers_at_drop hK L (W^4)] with q h r ho hq hr hv hw
  have ht : 0<(deficit q r).sqrt := Nat.sqrt_pos.mpr (deficit_pos hq.pos hr.pos)
  have hl : L.factorial^3 ≤ W*(deficit q r).sqrt :=
    (le_max_right ..).trans (Nat.le_mul_of_pos_right W ht)
  apply h r _ _ ho hq hr hv hw hl
  · exact (pow_le_pow_right₀ (Nat.factorial_pos L) (by decide : 1≤3)).trans' (by simp)
      |>.trans hl
  change (W*_)*(W*_)^3 ≤ W^4*_
  calc
    _ = W^4*((deficit q r).sqrt*(deficit q r).sqrt)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sqrt_le _) 2)

end Sampling
end Uniform
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Sampling.powers
#print axioms SuperGrowth.Triple.Uniform.Sampling.powers_at_drop
#print axioms SuperGrowth.Triple.Uniform.Sampling.scaled_powers_at_drop
