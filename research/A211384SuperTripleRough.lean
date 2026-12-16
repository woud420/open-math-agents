import A211384SuperTripleProgression

/-!
# Uniform alternatives at many prime or rough bases

One choice of the row works for at least K distinct arguments.
All arguments can be required to be prime except the half-predecessor
of a prime. Even that half-predecessor avoids every fixed finite
set of prime factors.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
namespace Sampling
open Finset
variable {K L : ℕ}

theorem large_primes (hK : 0<K) (C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∃ f : Fin K ↪ ℕ, ∀ i, (f i).Prime ∧ 3<f i ∧
      q≤3*f i ∧ 8*f i≤3*q ∧ C<Q 2 (f i) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (cluster C 20 (by decide))
  filter_upwards [block (by decide : 0<680) hK,block (by decide : 0<730) hK,
    eventually_ge_atTop (3*m)] with q h h' hq
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := h'
  by_cases he : ∀ i, C<Q 2 (f i)
  · refine ⟨f,fun i => ?_⟩
    obtain ⟨hp,hl,hu,hv⟩ := hf i
    exact ⟨hp,hl,by omega,by omega,he i⟩
  push Not at he
  obtain ⟨i,hi⟩ := he
  obtain ⟨_,_,hi₁,hi₂⟩ := hf i
  refine ⟨g,fun j => ?_⟩
  obtain ⟨hp,hl,hu,hv⟩ := hg j
  refine ⟨hp,hl,by omega,by omega,?_⟩
  by_contra! hj
  have hx : a (2*f i) ≤ C*a (f i) := by rw [←mul_Q];exact Nat.mul_le_mul_right _ hi
  have hy : a (2*g j) ≤ C*a (g j) := by rw [←mul_Q];exact Nat.mul_le_mul_right _ hj
  have := hm (f i) (by omega) (g j) (by omega) (by omega) hx hy
  omega

private theorem choose_side {P Q : ℕ → Prop} (f : Fin (2*K) ↪ ℕ)
    (h : ∀ i, P (f i) ∨ Q (f i)) :
    (∃ s : Finset ℕ, K ≤ s.card ∧ ∀ x∈s, P x) ∨
    (∃ s : Finset ℕ, K ≤ s.card ∧ ∀ x∈s, Q x) := by
  classical
  let t := univ.image f
  have ht : t.card=2*K := by
    unfold t
    rw [card_image_of_injective _ f.injective,card_univ,Fintype.card_fin]
  by_cases he : K ≤ (t.filter P).card
  · exact .inl ⟨_,he,fun _ hx => (mem_filter.mp hx).2⟩
  right
  have h₀ := card_filter_add_card_filter_not (s:=t) P
  refine ⟨t.filter (fun x => ¬P x),by omega,?_⟩
  intro x hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact (h i).resolve_left hp

def Group (K : ℕ) (P : ℕ → Prop) := ∃ s : Finset ℕ, K ≤ s.card ∧ ∀ x∈s, P x

def ScaledAnswers (q r E B L K : ℕ) : Prop :=
  Group K (fun t => t.Prime ∧ 3<t ∧ q≤3*t ∧ 8*t≤3*q ∧ Loss 3 3 E (t*r)) ∨
  Group K (fun t => t.Prime ∧ 3<t ∧ q≤3*t ∧ 8*t≤3*q ∧ ¬Balanced 2 t r B) ∨
  Group K (fun s => Rough L s ∧ ¬2∣s ∧ Nat.Prime (2*s+1) ∧
    3*r≤4*s ∧ 2*s+1<2*r ∧ ¬Balanced 2 q s B) ∨
  Group K (fun u => u.Prime ∧ 3*r≤2*u ∧ u<2*r ∧ ¬Balanced 2 q u B)

abbrev Answers (q r B L K : ℕ) := ScaledAnswers q r B B L K

theorem choose_alternative (hK : 0<K) (L C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r E B, q≤r → 3≤q →
      (∀ t s, 0<t → Nat.Prime (2*s+1) → 3*r≤4*s → 2*s+1≤2*r →
        q≤3*t → 8*t≤3*q → ¬Loss 3 3 E (t*r) →
        Balanced 2 t r B → Balanced 2 q s B → Balanced 2 q (2*s+1) B → Q 2 t ≤ C) →
      ScaledAnswers q r E B L K := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (rough_block (by omega : 0<2*K) L)
  filter_upwards [large_primes (by omega : 0<2*K) C,
    eventually_ge_atTop (m+10)] with q h hq₀ r E B ho _ ha
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := hm r (by omega)
  by_cases he : ∃ i, Balanced 2 q (g i) B ∧ Balanced 2 q (2*g i+1) B
  · obtain ⟨i,h₁,h₂⟩ := he
    obtain ⟨_,hy,hl,hu,_⟩ := hg i
    apply Or.imp_right (fun h => Or.inl h)
    apply choose_side f
    intro j
    obtain ⟨hp,hh,ht,ht',hb⟩ := hf j
    by_cases he : Loss 3 3 E (f j*r)
    · exact .inl ⟨hp,hh,ht,ht',he⟩
    exact .inr ⟨hp,hh,ht,ht',fun h₀ => hb.not_ge
      (ha _ _ hp.pos hy hl hu.le ht ht' he h₀ h₁ h₂)⟩
  right;right
  have hz := choose_side (P:=fun s => Rough L s ∧ ¬2∣s ∧ Nat.Prime (2*s+1) ∧
    3*r≤4*s ∧ 2*s+1<2*r ∧ ¬Balanced 2 q s B)
    (Q:=fun s => Nat.Prime (2*s+1) ∧ 3*r≤2*(2*s+1) ∧ 2*s+1<2*r ∧
      ¬Balanced 2 q (2*s+1) B) g (by
    intro i
    obtain ⟨ho,hy,hl,hu,ht⟩ := hg i
    by_cases hb : Balanced 2 q (g i) B
    · exact .inr ⟨hy,by omega,hu,fun hh => he ⟨i,hb,hh⟩⟩
    exact .inl ⟨ht,ho,hy,hl,hu,hb⟩)
  rcases hz with h|⟨s,hs,hs'⟩
  · exact .inl h
  right
  refine ⟨s.image (fun t => 2*t+1),?_,?_⟩
  · rw [card_image_of_injective _ (by intro a b h;dsimp at h;omega)]
    exact hs
  intro u hu
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
  exact hs' t ht

theorem alternatives (hK : 0<K) (L B G : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r, q≤r → q.Prime → r.Prime →
      a (4*(q*r)) ≤ G*M (2*q*r) → Answers q r B L K := by
  filter_upwards [choose_alternative hK L (54*B^4*G^2),eventually_ge_atTop 3]
    with q h hq₀ r ho hq hr ha
  exact h r B B ho hq₀ fun _ _ ht hy hl hu ht₀ ht₁ =>
    short_bound hq hr hq₀ ht hy hl hu ht₀ ht₁ ha

theorem at_drop (hK : 0<K) (L B : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r, q≤r → q.Prime → r.Prime →
      Q 2 (2*q*r)=2 → 2 < Q 2 (2*q*r-1) → Answers q r B L K := by
  filter_upwards [alternatives hK L B 4] with q h r ho hq hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hq.two_le) hr.two_le
  have ha := two_m (by omega) hv hw
  rw [show 2*(2*q*r)=4*(q*r) by ring] at ha
  exact h r ho hq hr ha

end Sampling
end Uniform
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Sampling.at_drop
#print axioms SuperGrowth.Triple.Uniform.Sampling.choose_alternative
#print axioms SuperGrowth.Triple.Uniform.Sampling.alternatives
