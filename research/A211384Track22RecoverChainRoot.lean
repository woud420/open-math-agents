import A211384Track22RecoverChainBase

/-!
# The square bound covers every index after the first halving
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem SlowLoss.root_quarter (h : SlowLoss n z q) (hi : 2 < i) (hs : 4*i ≤ z) :
    Q 2 i ≤ Nat.sqrt (4*Q 2 z) := by
  have hz := h.high
  have hu := h.wide
  have hn := h.first.binary.1
  let j := max (3*i) ((2*z+2)/3)
  have hh : 3*i ≤ j ∧ (2*z+2)/3 ≤ j ∧ 4*j ≤ 3*z := by
    unfold j;omega
  have ht := h.first.slow_base h.prime (by omega) (by omega) h.drop
  have hw := h.first.slow_middle h.prime (by omega) hu h.drop
  have ha := slow_fall (ht.trans_le (Nat.mul_le_mul_left 2 (term_mono hh.2.1))) hw
    le_rfl (by omega) (by omega)
  have hb := h.first.lower (by decide : 2 ≤ 2) hi hh.1 (by omega)
  have hc := h.first.lower (by decide : 2 ≤ 2) hi
    (by omega : 3*i ≤ 2*j) (by omega)
  exact Nat.le_sqrt.mpr ((Nat.mul_le_mul (Nat.le_of_succ_le hb)
    (Nat.le_of_succ_le hc)).trans ha.le)

def rootMiss (z : ℕ) : Finset ℕ :=
  (Ioc 2 (z/4)).filter fun i => Q 2 (i-1) < Q 2 i

theorem SlowLoss.miss (h : SlowLoss n z q) :
    #(rootMiss z) ≤ markExp (3*z) (Nat.sqrt (4*Q 2 z)) := by
  refine mark_rises (f:=fun i => i-1) (g:=fun i => i) (k:=2) (by decide) ?_ ?_
  · intro i hi
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
    exact ⟨by omega,by omega,by omega,h.root_quarter hl (by omega)⟩
  · intro i _ j _ hij
    omega

theorem ap_quarter (hz : 120 ≤ z) {m : ℕ} (hp : p ∈ apBand m c z) :
    markS p+3 ≤ z := by
  have hi := (mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).2
  have hf := (Nat.le_floor_iff (by positivity)).mp hi
  have h₁ : 15*p ≤ 11*z := by exact_mod_cast (show (15:ℝ)*p ≤ 11*z by linarith)
  unfold markS
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.SlowLoss.root_quarter
#print axioms A211384Rounding.LastFall.SlowLoss.miss
#print axioms A211384Rounding.LastFall.ap_quarter
