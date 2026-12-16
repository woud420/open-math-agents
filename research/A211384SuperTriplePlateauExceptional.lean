import A211384SuperTriplePlateauSupport
import A211384SuperTriplePlateauClose

/-!
# Uniform harmonic mass of exceptional support primes

At a drop, the terms at the primes d up to n/p can share too much
support with any of the terms indexed by s≤1.8p only on a set of
bounded reciprocal sum. All s and all powers are tested together.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


namespace Support
open Finset PairWindow A211384Strong PrimeSieve

def Excess (n p d : ℕ) : Prop :=
  d.Prime ∧ ∃ s b i : ℕ, 0 < s ∧ 5*s ≤ 9*p ∧ b ∣ a s ∧ b ∣ a d^i ∧ 4*row n p < b

noncomputable def exceptional (n p : ℕ) : Finset ℕ := by
  classical
  exact PrimeSieve.E (Excess n p) (n/p)

theorem cross (hn : 3 ≤ n) (hp : p.Prime) (hd : p ∣ n)
    (hv : Q 2 n = 2) (hw : 2 < Q 2 (n-1)) (hx : 3 ≤ n/p)
    (hy : 10*y ≤ 11*(n/p)) :
    Cross false (Excess n p) (fun t => t.Prime ∧ n/p < t ∧ t ≤ y) := by
  refine ⟨fun h => h.1,by simp,fun h => h.1,?_⟩
  intro d t hf hg he
  obtain ⟨hd',s,b,i,hs₀,hs,hb,hi,ht⟩ := hf
  obtain ⟨ht',hl,hu⟩ := hg
  have hh : t % d = 1 := he.resolve_right (by simp)
  have hdiv := (Nat.modEq_iff_dvd' ht'.one_lt.le).mp (show 1 ≡ t [MOD d] by
    change 1 % d = t % d
    rw [hh,Nat.mod_eq_of_lt hd'.one_lt])
  have hc : (a (t-1)).Coprime (a t) := by
    rw [OMA.A211384.prime_increment t (by omega) ht']
    simp
  have h₀ := hc.of_dvd_left (term_dvd hdiv)
  exact ht.not_ge (away hn hp hd hv hw hl.le (by omega) hs₀ hs hb
    ((h₀.pow_left i).of_dvd_left hi))

theorem mass_bound :
    ∃ C : ℝ, ∀ᶠ x : ℕ in atTop, ∀ n p : ℕ, x = n/p → 3 ≤ n → p.Prime → p ∣ n →
      Q 2 n = 2 → 2 < Q 2 (n-1) → PrimeSieve.harmonic (exceptional n p) ≤ C := by
  classical
  obtain ⟨B,hB,hb⟩ := cross_count
  refine ⟨128*B,?_⟩
  filter_upwards [Shift.Close.fraction,eventually_ge_atTop 20] with x hx hx₀ n p h hn hp hd hv hw
  subst x
  let y := 11*(n/p)/10
  obtain ⟨hg,hp',_⟩ := hx y (by unfold y;omega) (by unfold y;omega)
  have hl : n/p ≤ y := by unfold y;omega
  let G := fun t : ℕ => t.Prime ∧ n/p < t ∧ t ≤ y
  have hc : Cross false (Excess n p) G := cross hn hp hd hv hw (by omega) (by unfold y;omega)
  have ht := hb false (Excess n p) G hc y
  have hg' : PrimeSieve.E G y = Pr y \ Pr (n/p) := by
    ext t
    simp only [PrimeSieve.E,G,Pr,mem_filter,mem_Ioc]
    grind
  have hxy : Pr (n/p) ⊆ Pr y := filter_subset_filter _ (Ioc_subset_Ioc_right hl)
  have h₀ : (#(Pr y):ℝ) ≤ 128*#(Pr y \ Pr (n/p)) := by
    have := card_sdiff_add_card_eq_card hxy
    exact_mod_cast (show #(Pr y) ≤ 128*#(Pr y \ Pr (n/p)) by omega)
  have hs : 0 < (#(Pr y \ Pr (n/p)):ℝ) := by
    have : (0:ℝ) < #(Pr y) := by exact_mod_cast hp'
    linarith
  have h₁ : exceptional n p ⊆ PrimeSieve.E (Excess n p) y :=
    filter_subset_filter _ (Ioc_subset_Ioc_right hl)
  have h₂ : PrimeSieve.harmonic (exceptional n p) ≤
      PrimeSieve.harmonic (PrimeSieve.E (Excess n p) y) :=
    sum_le_sum_of_subset_of_nonneg h₁ (by intros;positivity)
  rw [hg',weight,ite_eq_right (by decide : ¬false=true),one_mul] at ht
  have h₃ := Real.add_one_le_exp (PrimeSieve.harmonic (PrimeSieve.E (Excess n p) y))
  by_contra! he
  have h₄ : 128*B < Real.exp (PrimeSieve.harmonic (PrimeSieve.E (Excess n p) y)) := by linarith
  linarith [mul_le_mul_of_nonneg_left h₀ hB,mul_lt_mul_of_pos_left h₄ hs]

end Support
end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.Support.mass_bound
