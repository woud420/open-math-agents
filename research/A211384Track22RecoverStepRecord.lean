import A211384Track22RecoverStepFitBits

/-!
# A doubling record with a triple logarithm in the exponent
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {h L : ℕ}

theorem StepWindow.plan (h₀ : StepWindow k L h) :
    StepPlan k (13*h) (2^(L/2)) (2^(11*h)) (2^(8*L)) ((2^(11*h))^(L/h+1))
      ((2^(11*h))^(2^(L/h+1))) (14*L) (20*L) (2^(3*h)) (2^(4*h)) := by
  have ht := h₀.room
  have hl := h₀.low
  have hh := h₀.depth
  exact ⟨by omega,Nat.le_trans (by decide : 12 ≤ 2^4) (Nat.pow_le_pow_right (by decide)
    (by omega)),Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 8*L),by omega,
    Nat.pow_pos (Nat.two_pow_pos _),Nat.pow_le_pow_right (by decide) (by omega),
    h₀.supply,h₀.primePower,h₀.subsets,h₀.subset_size,h₀.period,h₀.price,Nat.two_pow_pos _⟩

theorem StepWindow.breaks (h₀ : StepWindow k L h)
    (hc : BinaryCap r (2^(13*h+(k+2^(L/2))))) :
    2^(k-2^(L/2)-8*L) < r^(13*h+1) := by
  obtain ⟨A,B,ha⟩ := h₀.anchor
  have hl := h₀.low
  have ht := h₀.room
  exact h₀.plan.breaks ha (by omega) h₀.right (by omega) hc

theorem StepWindow.record (h₀ : StepWindow k L h) :
    ∃ d, 1 < d ∧ d ≤ 2^(13*h+(k+2^(L/2))) ∧
      2^(k-2^(L/2)-8*L) < Q 2 d^(13*h+1) := by
  have ht := h₀.room
  have hl := h₀.low
  let S := Icc 2 (2^(13*h+(k+2^(L/2))))
  have hh : S.Nonempty := ⟨2,mem_Icc.mpr ⟨le_rfl,Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 1 ≤ 13*h+(k+2^(L/2)))⟩⟩
  obtain ⟨d,hd,hg⟩ := S.exists_max_image (Q 2) hh
  obtain ⟨hx,hy⟩ := mem_Icc.mp hd
  exact ⟨d,hx,hy,h₀.breaks (fun i hi hu => hg _ (mem_Icc.mpr ⟨hi,hu⟩))⟩

theorem step_window (hk : 2^512 ≤ k) :
    StepWindow k (Nat.log 2 k) (Nat.log 2 (Nat.log 2 k)+1) := by
  have hh := Nat.le_log_of_pow_le (by decide) hk
  have hx : 0 < k := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hk
  exact ⟨hh,Nat.pow_log_le_self _ hx.ne',Nat.lt_pow_succ_log_self (by decide) k,
    Nat.lt_pow_succ_log_self (by decide) _,by
      rw [Nat.add_sub_cancel]
      exact Nat.pow_log_le_self _ ((lt_of_lt_of_le (by decide : 0 < 512) hh).ne')⟩

theorem smooth_record (hk : 2^512 ≤ k) :
    ∃ d, 1 < d ∧ d ≤ 2^(13*(Nat.log 2 (Nat.log 2 k)+1)+(k+2^(Nat.log 2 k/2))) ∧
      2^(k-2^(Nat.log 2 k/2)-8*Nat.log 2 k) <
        Q 2 d^(13*(Nat.log 2 (Nat.log 2 k)+1)+1) := (step_window hk).record

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.StepWindow.plan
#print axioms A211384Rounding.LastFall.StepWindow.breaks
#print axioms A211384Rounding.LastFall.StepWindow.record
#print axioms A211384Rounding.LastFall.step_window
#print axioms A211384Rounding.LastFall.smooth_record
