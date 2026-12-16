import A211384SuperTripleInteriorPrimes

/-!
# Uniform choice of a family of multipliers at every intermediate scale
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

theorem common (K : ℕ) :
    ∃ T : ℕ, 100 ≤ T ∧ ∀ n x y : ℕ, T≤x → 0<n → n≤x*y →
      100*(x*y) ≤ 101*n → Q 2 n=2 →
      Family n x y 2100 10 K ∨ Family n x y 1280 16 K := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (above_two ((2^(K+1))^2) 5 2 (by decide) (by decide))
  obtain ⟨U,hU⟩ := eventually_atTop.mp (superpolynomial 5)
  have hk : 0 < (2:ℕ)^K := by positivity
  refine ⟨100+L+U+2^(K+1),by omega,?_⟩
  intro n x y hx hn hl hu hv
  have hs : ∀ t, x≤t → t^5 < a t := fun t ht => hU t (by omega)
  by_cases hh : 2^(K+1)*a (11*x/10) < a (17*x/10)
  · left
    apply build hv hn (by omega) hs (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hh
    intro p hp hp'
    have h₁ := Nat.mul_le_mul hp (show 10*x ≤ 10*(11*x/10) by omega)
    have h₂ := Nat.mul_le_mul hp' (show 10*(17*x/10) ≤ 18*x by omega)
    constructor <;> nlinarith only [h₁,h₂,hn,hl,hu]
  have h := hL (11*x/10) (by omega) (29*x/10) (by omega)
  rw [sq,mul_assoc] at h
  have hh' := (Nat.mul_le_mul_left _ (le_of_not_gt hh)).trans_lt h
  right
  apply build hv hn (by omega) hs (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hh'
  intro p hp hp'
  have h₁ := Nat.mul_le_mul hp (show 16*x ≤ 10*(17*x/10) by omega)
  have h₂ := Nat.mul_le_mul hp' (show 10*(29*x/10) ≤ 30*x by omega)
  constructor <;> nlinarith only [h₁,h₂,hn,hl,hu]

theorem prime_family (h : Family n x y i j K)
    (f : Fin K ↪ ℕ)
    (hf : ∀ u, (f u).Prime ∧ 3<f u ∧ i*y ≤ 2000*f u ∧ 2000*f u ≤ (i+1)*y)
    (hi : i=2100 ∨ i=1280) :
    ∃ d, x<d ∧ d≤3*x ∧ d^2 < a d-a (d-1) ∧ ¬d.Prime ∧ a d < 2^(K+1)*(d*M d) ∧
      ∀ u, (f u).Prime ∧ y≤2*f u ∧ f u≤2*y ∧ n<f u*(d-1) ∧ f u*d<2*n ∧
        Q (f u) d < Q (f u) (d-1) := by
  let s := Finset.univ.map f
  have hs : s.card ≤ K := by simp [s]
  have h₀ : ∀ p ∈ s, i*y ≤ 2000*p ∧ 2000*p ≤ (i+1)*y := by
    intro p hp
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hp
    exact (hf u).2.2
  obtain ⟨d,hl,hu,h₁,h₂,h₃,h₄,_⟩ := h s hs h₀
  refine ⟨d,hl,hu,h₂,h₃,h₄,fun u => ?_⟩
  obtain ⟨hp,_,hp₁,hp₂⟩ := hf u
  exact ⟨hp,by rcases hi with rfl | rfl <;> omega,by rcases hi with rfl | rfl <;> omega,
    h₁ _ (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩)⟩

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.common
#print axioms SuperGrowth.Triple.Interior.prime_family
