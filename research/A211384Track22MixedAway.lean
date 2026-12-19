import A211384Track22MixedSpace
import A211384Track22FourOddDistinct
import A211384Track22Smooth

/-!
# Spreading bounded prime factors at an unbounded common multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.mixed_away (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y →
      ∀ p q, Factor y p → Factor y q → p<q → q≤22 → 2*p<q := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  obtain ⟨w,hw⟩ := hg.triples.large_factor b (u+23)
  refine ⟨w,?_⟩
  intro n y h hy p q hp hq hl hh
  obtain ⟨r,hr,hd,hi⟩ := hw n y h.before hy h.low.2.1 h.odd h.low.2.2
  have hf : Factor y r := ⟨hr,hd⟩
  have he := Nat.mul_le_mul_right r (by omega : p+1≤q)
  rw [Nat.add_mul,Nat.one_mul] at he
  have h₁ := h.pair hp hf (by omega)
  have h₂ := h.pair hq hf (by omega)
  have := Nat.le_mul_of_pos_left r (by have := hp.prime.large;omega : 0<p)
  apply Nat.lt_of_not_ge
  intro ht
  have := Nat.mul_le_mul_right r ht
  rw [Nat.mul_assoc] at this
  exact hu n _ _ h.before (by omega) (by omega) this h₂.2.1 h₁.2.2 h₂.2.2

theorem AboveTwo.mixed_eleven_big (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → 11∣y → a y≤c*modulus y →
      ∀ p, Factor y p → p≠11 → 22≤p := by
  obtain ⟨u,hu⟩ := hg.mixed_away b
  obtain ⟨v,hv⟩ := hg.odd_small b c
  refine ⟨u+v,?_⟩
  intro n y h hy he hm p hp hn
  have hi := hu n y h (by omega)
  have h₁ : Factor y 11 := ⟨elevenPrime,he⟩
  by_cases ht : 11<p
  · exact Nat.le_of_not_lt (fun hh => by have := hi _ _ h₁ hp ht (by omega);omega)
  have := hi _ _ hp h₁ (by omega) (by decide)
  have := hp.prime.large
  have h₂ : ¬2∣p := fun hd => h.odd (Nat.dvd_trans hd hp.dvd)
  have h₃ : 3∣y ∨ 5∣y := by
    rcases (by omega : p=3 ∨ p=5) with rfl|rfl
    · exact .inl hp.dvd
    · exact .inr hp.dvd
  exact False.elim (Nat.not_le_of_lt (hv n y h.before (by omega) h.low.2.1 h.odd h₃ h.low.2.2) hm)

theorem AboveTwo.mixed_spare (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → a y≤c*modulus y →
      ∀ p q r, ∃ s, Factor y s ∧ s≠p ∧ s≠q ∧ s≠r := by
  obtain ⟨w,hw⟩ := hg.odd_four_distinct b c
  refine ⟨w,?_⟩
  intro n y h hy hm p q r
  obtain ⟨i,j,k,l,hi,hj,hk,hl,_,_,_,_,_⟩ :=
    hw n y h.before hy h.low.2.1 h.odd h.low.2.2 hm
  apply Classical.byContradiction
  intro he
  have fail (s) (hs : Factor y s) : s=p ∨ s=q ∨ s=r := by
    by_cases hp : s=p
    · exact .inl hp
    by_cases hq : s=q
    · exact .inr (.inl hq)
    exact .inr (.inr (Classical.byContradiction fun hr => he ⟨s,hs,hp,hq,hr⟩))
  have := fail i hi
  have := fail j hj
  have := fail k hk
  have := fail l hl
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.mixed_away
#print axioms A211384Rounding.AboveTwo.mixed_eleven_big
#print axioms A211384Rounding.AboveTwo.mixed_spare
