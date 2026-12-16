import A211384SuperTriplePowerRows

/-!
# Monochromatic grids of prime pairs
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
namespace Sampling
variable {K L E m n : ℕ}
open Finset

private theorem select_color {α : Type} [Fintype α] [Nonempty α]
    (h : Fintype.card α * K ≤ n) (f : Fin n → α) :
    ∃ c, ∃ g : Fin K ↪ Fin n, ∀ i, f (g i) = c := by
  classical
  have hx : ∃ c, K ≤ Fintype.card {i // f i = c} := by
    by_contra! hh
    have hc := Finset.sum_lt_sum_of_nonempty (s:=univ)
      (f:=fun c => Fintype.card {i // f i = c}) (g:=fun _ => K)
      Finset.univ_nonempty (fun c _ => hh c)
    simp only [Fintype.card_subtype,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hc
    have he : #(univ : Finset (Fin n)) = ∑ c, #{i | f i = c} :=
      Finset.card_eq_sum_card_fiberwise (f:=f) (fun _ _ => Finset.mem_univ _)
    rw [←he,Finset.card_univ,Fintype.card_fin] at hc
    omega
  obtain ⟨c,hc⟩ := hx
  rw [←Fintype.card_fin K] at hc
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨c,g.trans (Function.Embedding.subtype _),fun i => (g i).2⟩

theorem monochrome (f : Fin (4*K) → Fin (4^(4*K)*K) → Fin 4) :
    ∃ c, ∃ (u : Fin K ↪ Fin (4*K)) (v : Fin K ↪ Fin (4^(4*K)*K)),
      ∀ i j, f (u i) (v j) = c := by
  obtain ⟨w,v,hv⟩ := select_color (K:=K)
    (α:=Fin (4*K) → Fin 4) (n:=4^(4*K)*K)
    (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]) (fun j i => f i j)
  obtain ⟨c,u,hu⟩ := select_color (K:=K) (by rw [Fintype.card_fin]) w
  exact ⟨c,u,v,fun i j => (congrFun (hv j) (u i)).trans (hu i)⟩

structure Nearby (i q x : ℕ) : Prop where
  prime : x.Prime
  gt : 3<x
  band : i=72 ∨ i=75
  lower : i*q ≤ 100*x
  upper : 100*x ≤ (i+1)*q

theorem near_block (hK : 0<K) {b : ℕ} (hb : b=72 ∨ b=75) :
    ∀ᶠ q : ℕ in atTop, ∃ f : Fin K ↪ ℕ, ∀ i, Nearby b q (f i) := by
  filter_upwards [block (show 0<20*b by omega) hK] with q h
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun i => ?_⟩
  obtain ⟨hp,ht,hl,hu⟩ := hf i
  rw [mul_assoc] at hl
  rw [add_mul,mul_assoc] at hu
  exact ⟨hp,ht,hb,by omega,by rw [add_mul];omega⟩

theorem prime_grid (hK : 0<K) :
    ∀ᶠ q : ℕ in atTop, ∀ r, q≤r → ∀ P : Fin 4 → ℕ → ℕ → Prop,
    (∀ x y, Nearby 72 q x → Nearby 75 r y → ∃ c, P c x y) →
    ∃ c, ∃ f g : Fin K ↪ ℕ, (∀ i, Nearby 72 q (f i)) ∧
      (∀ j, Nearby 75 r (g j)) ∧ ∀ i j, P c (f i) (g j) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (near_block
    (show 0<4^(4*K)*K by positivity) (b:=75) (by decide))
  filter_upwards [near_block (by omega : 0<4*K) (b:=72) (by decide),eventually_ge_atTop m]
    with q h hq r ho P hp
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := hm r (by omega)
  choose χ hχ using fun i j => hp _ _ (hf i) (hg j)
  obtain ⟨c,u,v,hc⟩ := monochrome χ
  refine ⟨c,u.trans f,v.trans g,fun i => hf _,fun j => hg _,fun i j => ?_⟩
  rw [←hc i j]
  exact hχ (u i) (v j)

end Sampling
end Uniform
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Sampling.monochrome
#print axioms SuperGrowth.Triple.Uniform.Sampling.prime_grid
