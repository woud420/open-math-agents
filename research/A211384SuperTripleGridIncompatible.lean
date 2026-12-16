import A211384SuperTripleGridFinite

/-!
# The two geometric progressions cannot coexist
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k D : ℕ}


variable {w X Y Z i j : ℕ}


variable {b c s : ℕ}


variable {a' : ℝ}

theorem Tail.law (h : Tail b s) (g : Good b s) (hc : 0<curve b s) :
    ∃ e : ℕ, 0<e ∧ ∀ x, 0<x → row b (s*x) = row b s + L (x^e) := by
  let α := curve b s/L b
  have hp : 0<α := div_pos hc (L_pos h.pos)
  have he : curve b s = L b*α := by
    unfold α
    rw [mul_div_cancel₀ _ (L_pos h.pos).ne']
  have hb : 0<b := by have := h.pos;omega
  obtain ⟨e,h₀⟩ := force_integral (Q_pos hb h.start) hp
    (fun x hx => ⟨Q b (s*x),h.integral g hx he hp⟩)
  have he' : 0<e := by rw [h₀] at hp;exact_mod_cast hp
  refine ⟨e,he',fun x hx => ?_⟩
  rw [h.scaling g hx he hp,L_pow,h₀,mul_comm]

theorem build_tail (hb : 1<b) (hs : 0<s) (hg : Good b s)
    (hf : ∀ i, curve b (b^i*s) = curve b s) :
    Tail b s := by
  have hb' : 0<b := by omega
  refine ⟨hb,hs,hf,?_,?_⟩
  · intro x hx i
    rw [mul_comm (b^i) s]
    exact (hg (b^i) x (by positivity) hx).1
  intro x hx i
  have h₀ := (hg (b^i*x) b (by positivity) hb').1
  rwa [show b^i*s*x=s*(b^i*x) by ring,show b^(i+1)*s*x=s*(b^i*x)*b by ring]

theorem incompatible (h : Tail 3 s) (h' : Tail 5 t) (g : Good 3 s) (g' : Good 5 t)
    (hc : 0<curve 3 s) (hc' : 0<curve 5 t) : False := by
  obtain ⟨e,he,ha⟩ := h.law g hc
  obtain ⟨v,hv,hb⟩ := h'.law g' hc'
  have hs := h.start
  have ht := h'.start
  have h₁ := ha (t*5) (by positivity)
  have h₂ := ha t ht
  have h₃ := hb (s*3) (by positivity)
  have h₄ := hb s hs
  rw [mul_pow,L_mul (by positivity) (by positivity)] at h₁ h₃
  have h₅ : L (5^e) = L (3^v) := by
    unfold row at h₁ h₂ h₃ h₄
    simp only [mul_comm,mul_left_comm,mul_assoc] at h₁ h₂ h₃ h₄
    linarith only [h₁,h₂,h₃,h₄]
  have h₆ : (5:ℕ)^e=3^v := le_antisymm (L_le (by positivity) (by positivity) h₅.le)
    (L_le (by positivity) (by positivity) h₅.ge)
  have h₇ : 3∣5^e := by rw [h₆];exact dvd_pow_self _ hv.ne'
  exact (by decide : ¬3∣5) (Nat.prime_three.dvd_of_dvd_pow h₇)

theorem Rigid.tail (h : Rigid) (D : ℕ) :
    ∃ s, D≤s ∧ 0<s ∧ 0<curve 3 s ∧ (Good 3 s → Tail 3 s) := by
  obtain ⟨i,c,hc,he⟩ := h
  have h₀ (j : ℕ) (hj : i≤j) : curve 3 (3^j) = L c := by
    unfold curve
    rw [←pow_succ',row_log (by decide) (by positivity),row_log (by decide) (by positivity),
      he j hj,L_mul (by omega) (Grid_Q_pos _),add_sub_cancel_right]
  refine ⟨3^(i+D),(show D≤ i+D by omega).trans (Nat.lt_pow_self (by decide : 1<3)).le,
    by positivity,?_,fun g => build_tail (by decide) (by positivity) g ?_⟩
  · rw [h₀ _ (by omega)]
    exact L_pos hc
  intro j
  rw [←pow_add,h₀ _ (by omega),h₀ _ (by omega)]

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.incompatible
#print axioms SuperGrowth.Triple.Uniform.Grid.Rigid.tail
