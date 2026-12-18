import A211384Aligned20Flat
import A211384GrowthTripleHighFloors

/-!
# Required length of an aligned prime gap
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

private theorem left_doubled (h : Aligned n p q l V) (he : ¬Decrease n)
    (hd : 2∣l+1) : mult 2 (p-1)=mult 2 (q-p) := by
  have ht := h.grid_gap.1
  obtain ⟨s,hs⟩ := hd
  have hs₀ := Nat.pos_of_mul_pos_left (show 0<2*s by omega)
  have hl := h.size
  have ho : ¬2∣l := by omega
  have h₀ := mono_product he hs₀ (ht.trans (Nat.le_mul_of_pos_left _ (by decide : 0<2)))
    hl (.inr ho) (by convert h.grid_gap.2 using 1;rw [hs];ring)
  have h₁ := h.quotients.2.2.1.trans (h.grid_split he).2.2.symm
  have aux (x : ℕ) (hx : 0<x) : mult (l+1) x=mult s (2*x)*mult 2 x := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hx)
    rw [←mult_eq,mul_assoc,←mult_eq,←mult_eq,hs,mul_comm 2 s,mul_assoc]
  rw [aux (p-1) (by have := h.odd;omega),aux _ (by omega),
    h.cofactor.1,mul_left_comm 2] at h₁
  have h₂ := Nat.mul_le_mul_right (mult 2 (q-p)) h₀
  rw [←h₁] at h₂
  rw [h.cofactor.1]
  have h₃ := Nat.le_of_mul_le_mul_left h₂ (hs₀.trans_le (mult_lower
    (Nat.mul_pos hl (by omega)) s))
  apply le_antisymm h₃
  exact mono_product he (by decide) ht hl (.inr ho)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 2≤l+1))).trans_lt h.grid_gap.2)

theorem doubling (h : Aligned n p q l V) (he : ¬Decrease n) :
    mult 2 (p-1) ≤ mult 2 (q-p) ∧
    (2∣l → mult 2 (q-1) = mult 2 (q-p)) ∧
    (2∣l+1 → mult 2 (p-1) = mult 2 (q-p)) := by
  refine ⟨?_,h.row_at_right he,h.left_doubled he⟩
  by_cases ho : 2∣l+1
  · exact (h.left_doubled he ho).le
  rw [← h.row_at_right he (show 2∣l by omega)]
  exact h.monotone h.limits.2.1 le_rfl (by have := h.order;omega) (by omega)

open A211384GreedyTable.Fifth

private theorem low_cap (ht : 0<t) (hm : t≤32) : mult 2 t<512 := by
  have h₀ : ∀ i : Fin 33, 0< i.val → table5 (2*i.val)<512*table5 i.val := by decide +kernel
  have h₁ : table5 (2*t)<512*table5 t := h₀ ⟨t, by omega⟩ ht
  rw [table_eq (2*t) (by omega) (by omega),table_eq t ht (by omega),mult_eq] at h₁
  exact Nat.lt_of_mul_lt_mul_right h₁

theorem strong_gap (h : Aligned n p q l V) (he : ¬Decrease n) :
    6000≤q-p ∧ 2^36≤ mult 2 (q-p) := by
  obtain ⟨hp,_,hn⟩ := h.limits
  have h₀ := h.doubling he
  have h₁ := h.order
  have h₂ := (double_floor (small he) (n:=p-1) (by omega) (by omega)).trans h₀.1
  have h₃ : 32<q-p := lt_of_not_ge (fun hh => h₂.not_gt (low_cap (by omega) hh))
  have h₄ : 12000≤p-1 := by
    by_contra! hh
    have h₅ := Nat.mul_le_mul_left l h₃
    rw [←h.cofactor.1] at h₅
    have h₆ := Nat.mul_le_mul (show l+1≤365 by omega) (show p≤12000 by omega)
    exact bounded _ (by rw [h.first];omega) h.bad
  have h₅ := (high_double he h₄ (by omega)).trans h₀.1
  exact ⟨le_of_not_gt (fun ht => by have := high_cap (by omega) ht;omega),h₅⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.doubling
#print axioms A211384Reflect19.Aligned.strong_gap
