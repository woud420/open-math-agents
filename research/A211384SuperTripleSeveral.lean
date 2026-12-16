import A211384SuperTriplePrimeBlocks

/-!
# Many decreases on earlier prime scales in an even triple

All the larger indices are distinct. The indices of the smaller
quotients are either all r or all distinct prime multiples of r.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
variable {K i j : ℕ}

def PrimeRows (p r B K : ℕ) : Prop :=
  (∃ f : Fin K ↪ ℕ, ∀ i, (f i).Prime ∧ 3<f i ∧ f i<2*p ∧ B*Q 2 (f i*r)<Q 2 r) ∨
  (∃ f : Fin K ↪ ℕ, ∀ i, (f i).Prime ∧ 3<f i ∧ 9*f i<4*p ∧
      B*Q 3 (3*(f i*r))<Q 3 (f i*r))

theorem several_rows (hK : 0<K) (B G : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ᶠ r : ℕ in atTop, r.Prime →
      a (2*(2*p*r)) ≤ G*M (2*p*r) → PrimeRows p r B K := by
  filter_upwards [row_prime_block (show 0<2*K by omega)] with p h hp
  obtain ⟨f,g,hf,hg,hs⟩ := h
  filter_upwards [grid_rows hp B G f g hs] with r h hr ha
  have hi : K ≤ 2*K := by omega
  rcases h hr ha with h|h
  · left
    let i := Fin.castLEEmb hi
    exact ⟨i.trans g,fun j => ⟨(hg _).1,(hg _).2,(hs (i j) (i j)).2.2.2,h _⟩⟩
  let s := Finset.univ.filter (fun i => B*Q 2 (f i*r)<Q 2 r)
  by_cases h₀ : K ≤ s.card
  · left
    let i := s.orderEmbOfCardLe h₀
    exact ⟨i.toEmbedding.trans f, fun j => ⟨(hf _).1,(hf _).2,
      by have := (hs (i j) (i j)).2.1; change f (i j) < 2*p;omega,
      (Finset.mem_filter.mp (s.orderEmbOfCardLe_mem h₀ j)).2⟩⟩
  right
  have h₁ : K ≤ sᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  let i := sᶜ.orderEmbOfCardLe h₁
  refine ⟨i.toEmbedding.trans f,fun j => ⟨(hf _).1,(hf _).2,(hs (i j) (i j)).2.1,?_⟩⟩
  apply (h (i j)).resolve_left
  intro h₂
  exact (Finset.mem_compl.mp (sᶜ.orderEmbOfCardLe_mem h₁ j))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂⟩)

theorem several_drop (hK : 0<K) (B : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ᶠ r : ℕ in atTop, r.Prime →
      Q 2 (2*p*r)=2 → 2 < Q 2 (2*p*r-1) → PrimeRows p r B K := by
  filter_upwards [several_rows hK B 4] with p h hp
  filter_upwards [h hp] with r h hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hp.two_le) hr.two_le
  exact h hr (two_m (by omega) hv hw)

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.several_rows
#print axioms SuperGrowth.Triple.several_drop
