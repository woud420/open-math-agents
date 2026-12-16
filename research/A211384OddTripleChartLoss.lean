import A211384OddTripleCharts

/-!
# Summing the loss and the cost at the top of the chart
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

variable {j i : ℕ}

variable {P : ℕ}

open Finset


namespace Certificate

theorem rows_loss {l : List Entry} (hd : 0<d) (hb : 0<B)
    (hs : ∀ u∈l, 0<u.s ∧ 0<u.t ∧ 0<u.w) (hn : ∀ u∈l, ¬u.dip B d) :
    total d (l.map (fun u => u.s*u.w)) + total d (l.map (fun u => u.t*u.w)) ≤
      total d (l.map (fun u => u.s*u.t*u.w)) + total d (l.map (fun u => u.w)) +
      l.length*tax B := by
  induction l with
  | nil => simp [total]
  | cons u l ih =>
    obtain ⟨hs₀,ht,hw⟩ := hs u List.mem_cons_self
    have h := bound_log hs₀ ht (Nat.mul_pos hw hd) hb
      (le_of_not_gt (hn u List.mem_cons_self))
    have h₀ := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
      (fun u hu => hn u (List.mem_cons_of_mem _ hu))
    unfold total at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have h₁ : W (u.s*u.w*d) + W (u.t*u.w*d) ≤
        W (u.s*u.t*u.w*d) + W (u.w*d) + tax B := by
      rw [mul_assoc u.s u.w,mul_assoc u.t u.w,mul_assoc (u.s*u.t),mul_assoc u.s u.t]
      exact h
    linarith only [h₁,h₀]

theorem add_chart {c : Chart} (h : Base 2 q r B)
    (hc : valid q c) (hd : span r d) (hn : ∀ u∈c.rows, ¬u.dip B d) :
    W ((2*c.gap+1)*d) ≤
      W (c.gap*d) + c.num*price 2 q r + c.rows.length*tax B := by
  have hr := h.hr.pos
  have hd' : 0<d := by unfold span at hd;omega
  have h₁ := rows_loss hd' h.hb (fun u hu => by
    obtain ⟨hs,ht,_,_,hw,_⟩ := hc.2.2.2.2.1 u hu
    exact ⟨by omega,ht.pos,by omega⟩) hn
  have h₂ := compare hd' hc h.hq.pos
  obtain ⟨hd₀,hd₁⟩ := hd
  have h₃ := W_mono (by omega : 0<31*d) hd₀
  have h₄ := W_mono (by omega : 0<2*r) (by omega : 2*r≤64*d)
  have h₅ := W_mono (Nat.mul_pos h.hq.pos hr)
    (show q*r≤32*q*d by nlinarith only [Nat.mul_le_mul_left q hd₁])
  have h₆ := W_mono (Nat.mul_pos (Nat.mul_pos (by decide : 0<124) h.hq.pos) hd')
    (show 124*q*d≤2*(2*q*r) by nlinarith only [Nat.mul_le_mul_left q hd₀])
  have h₇ : W (124*q*d) + W (31*d) ≤ price 2 q r + W (64*d) + W (32*q*d) := by
    linarith only [h.logbound,h₃,h₄,h₅,h₆]
  have h₈ := mul_le_mul_of_nonneg_left h₇ (Nat.cast_nonneg (α:=ℝ) c.num)
  unfold total at h₁
  unfold total left right at h₂
  simp only [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
    nsmul_eq_mul,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h₂
  linarith only [h₁,h₂,h₈]

end Certificate
end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Certificate.add_chart
