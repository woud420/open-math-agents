import A211384BoxUpper
import A211384BoxConclusion

/-!
# Packing large final intervals at square indices

For p<q the intervals [p(p−1),p²] and [q(q−1),q²] are disjoint.
A width at least a(p)² costs logarithmic variation at least
a(p)²/a(p²). We sum these costs and use a second low square to
control the available variation up to the square of the first.
-/

noncomputable section
namespace A211384BoxPacking
open Finset Filter Topology A211384BoxUpper A211384Vaughan SuperGrowth
open OMA.S_oeis_a211384

def Big (p : ℕ) : Prop := (a p)^2 ≤ a (p^2)-a (p*(p-1))
def Low (H p : ℕ) : Prop :=
  p.Prime ∧ a (p^2) = a (p^2-1)+1 ∧ a (p^2) ≤ H * (a p)^2

def cost (p : ℕ) : ℝ := (a p:ℝ)^2 / a (p^2)

theorem cost_nonneg (p : ℕ) : 0 ≤ cost p := by unfold cost; positivity

theorem cost_le {p : ℕ} (hp : 2 ≤ p) (hw : Big p) :
    cost p ≤ L (p^2) - L (p*(p-1)) := by
  have h₀ : 0 < a (p^2) := pos _ (by positivity)
  have h₁ : 0 < a (p*(p-1)) := pos _ (Nat.mul_pos (by omega) (by omega))
  have h₂ : a (p*(p-1)) ≤ a (p^2) :=
    increasing.monotone (by rw [sq]; exact Nat.mul_le_mul_left p (Nat.sub_le ..))
  have h₃ : (a p:ℝ)^2 ≤ a (p^2) - (a (p*(p-1)):ℝ) := by
    rw [← Nat.cast_sub h₂]
    exact_mod_cast hw
  have htop : 0 < (a (p^2):ℝ) := by positivity
  have hleft : 0 < (a (p*(p-1)):ℝ) := by positivity
  have he := Real.one_sub_inv_le_log_of_pos (div_pos htop hleft)
  rw [inv_div, Real.log_div htop.ne' hleft.ne'] at he
  unfold cost L
  apply le_trans (div_le_div_of_nonneg_right h₃ htop.le)
  rw [sub_div,div_self htop.ne']
  exact he

theorem interval_sum {s : Finset ℕ} (hs : ∀ p ∈ s, 2 ≤ p ∧ Big p) {N : ℕ}
    (hN : ∀ p ∈ s, p^2 ≤ N) : ∑ p ∈ s, cost p ≤ L N := by
  induction s using Finset.strongInductionOn generalizing N with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty]
      exact Real.log_natCast_nonneg _
    let p := s.max' he
    have hp : p ∈ s := max'_mem s he
    have hp₂ := (hs p hp).1
    have hsub (q : ℕ) (hq : q ∈ s.erase p) : q^2 ≤ p*(p-1) := by
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      have hle : q ≤ p := le_max' _ _ hq
      rw [sq]
      exact Nat.mul_le_mul hle (by omega)
    have h₁ := ih (s.erase p) (erase_ssubset hp)
      (fun q hq => hs q (mem_erase.mp hq).2) hsub
    have h₂ := cost_le hp₂ (hs p hp).2
    have h₃ := Lmono (show 0 < p^2 by positivity) (hN p hp)
    rw [← add_sum_erase _ cost hp]
    linarith

theorem cap_log {p H : ℕ} (hp : 0 < p) (hH : 0 < H)
    (ha : a (p^2) ≤ H * (a p)^2) : L (p^2) ≤ Real.log H + 2*L p := by
  have hx := pos p hp
  have hy := pos (p^2) (by positivity)
  have he := Real.log_le_log (by exact_mod_cast hy : (0:ℝ) < a (p^2))
    (by exact_mod_cast ha : (a (p^2):ℝ) ≤ (H:ℝ)*(a p:ℝ)^2)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at he
  norm_num at he
  exact he

theorem nested {p H C : ℕ} (hp : 0 < p) (hH : 0 < H) (hC : 0 < C)
    (ha : a (p^2) ≤ H * (a p)^2) {s : Finset ℕ}
    (hs : ∀ q ∈ s, 2 ≤ q ∧ q ≤ p^2 ∧ Big q ∧ a (q^2) ≤ C * (a q)^2) :
    ∑ q ∈ s, cost q ≤ Real.log C + 2*Real.log H + 4*L p := by
  have hn := Real.log_natCast_nonneg C
  have hm := Real.log_natCast_nonneg H
  have hl : 0 ≤ L p := Real.log_natCast_nonneg _
  rcases s.eq_empty_or_nonempty with he|he
  · rw [he,sum_empty]
    positivity
  let q := s.max' he
  have hq : q ∈ s := max'_mem s he
  obtain ⟨hq₂,hqp,_,hqa⟩ := hs q hq
  have hq₀ : 0 < q := by omega
  have hN : ∀ d ∈ s, d^2 ≤ q^2 := fun d hd => Nat.pow_le_pow_left (le_max' s d hd) 2
  have hi := interval_sum (fun d hd => ⟨(hs d hd).1,(hs d hd).2.2.1⟩) hN
  linarith [cap_log hq₀ hC hqa,Lmono hq₀ hqp,cap_log hp hH ha]

theorem cost_floor {p C : ℕ} (hp : 0 < p) (hC : 0 < C)
    (ha : a (p^2) ≤ C * (a p)^2) : (C:ℝ)⁻¹ ≤ cost p := by
  have hx := pos p hp
  have hy := pos (p^2) (by positivity)
  rw [cost, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast ha

theorem nested_count {p H C : ℕ} (hp : 0 < p) (hH : 0 < H) (hC : 0 < C)
    (ha : a (p^2) ≤ H * (a p)^2) {s : Finset ℕ}
    (hs : ∀ q ∈ s, 2 ≤ q ∧ q ≤ p^2 ∧ Big q ∧ a (q^2) ≤ C * (a q)^2) :
    (#s:ℝ) ≤ C * (Real.log C + 2*Real.log H + 4*L p) := by
  have h := nested hp hH hC ha hs
  have hc : ∑ _q ∈ s, (C:ℝ)⁻¹ ≤ ∑ q ∈ s, cost q :=
    sum_le_sum (fun q hq => cost_floor (by have := (hs q hq).1; omega) hC (hs q hq).2.2.2)
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv] at hc
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (hc.trans h)

end A211384BoxPacking
