import A211384Track22FiniteTieSliceDiscount

/-!
# Each indispensable layer admits a greedy origin with an independent prime factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieLayers.first (h : TieLayers p x b l) (hp : 0<p) (hx : 0<x) (hd : d∈l) :
    ∃ i, 0< i ∧ i∣d ∧ (∀ j∈l, j≠d → ¬i∣j) ∧
      ¬tieAt p x i∣b^(i.log2+1)*tieExcept (tieLayer p x b) l d ∧
      ∀ j, 0<j → j< i → j∣i → tieAt p x j∣b^i.log2*tieExcept (tieLayer p x b) l d := by
  let m := l.filter (· != d)
  have hh : ¬TieLayerCover p x b m := fun he=>
    Nat.not_lt_of_le (h.least _ (h.sorted.filter _)
      (fun _ hi=>h.deleted _ (List.mem_filter.mp hi).1) he) (tie_filter_short hd)
  have hv : ¬tieLayer p x b d∣tieJoin (tieLayer p x b) m := by
    intro hv
    apply hh
    intro i hi he hd
    apply Nat.dvd_trans (h.ready i hi he hd)
    apply (tie_join_dvd _).mpr
    intro j hj
    by_cases he : j=d
    · rwa [he]
    exact (tie_join_dvd _).mp (Nat.dvd_refl _) j (List.mem_filter.mpr ⟨hj,by simp [he]⟩)
  rw [tie_layer_spec (Nat.pos_of_dvd_of_pos (h.deleted d hd).dvd hx)] at hv
  push Not at hv
  obtain ⟨i,⟨hi,he,hn⟩,hs⟩ := least_of_exists hv
  have h₁ : ∀ j∈l, j≠d → ¬i∣j := by
    intro j hj he' ht
    apply hn
    apply Nat.dvd_trans (tie_layer_term (Nat.pos_of_dvd_of_pos (h.deleted j hj).dvd hx) hi ht)
    exact (tie_join_dvd _).mp (Nat.dvd_refl _) j (List.mem_filter.mpr ⟨hj,by simp [he']⟩)
  refine ⟨i,hi,he,h₁,?_,?_⟩
  · intro ht
    rw [Nat.mul_comm] at ht
    exact hn ((residual_spec (tie_at_pos hp hi)).mpr ht)
  intro j hj hl hd
  have hg : tieDiscount p x b j∣tieExcept (tieLayer p x b) l d :=
    Classical.byContradiction (fun hg=>hs j hl ⟨hj,Nat.dvd_trans hd he,hg⟩)
  have ht := (residual_spec (tie_at_pos hp hj)).mp hg
  rw [Nat.mul_comm]
  exact Nat.dvd_trans ht (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow b (tie_log_drop hj hl hd)))

def tieEntry (p x b : Nat) (l : List Nat) (d i : Nat) :=
  residual (tieAt p x i) (b^i.log2*tieExcept (tieLayer p x b) l d)

theorem tie_entry_own (hp : 0<p) (hd : 0<d) (hi : 0< i) (he : i∣d) :
    residual (tieEntry p x b l d i) b∣tieMargin (tieLayer p x b) l d := by
  rw [tieEntry,←residual_cancel (tie_at_pos hp hi),
    show b^i.log2*tieExcept (tieLayer p x b) l d*b=
      b^(i.log2+1)*tieExcept (tieLayer p x b) l d by rw [Nat.pow_succ];ac_rfl,
    residual_cancel (tie_at_pos hp hi)]
  apply (residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) (tie_at_pos hp hi))).mpr
  exact Nat.dvd_trans (tie_layer_term hd hi he)
    ((residual_spec (tie_layer_pos hp hd)).mp (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.TieLayers.first
#print axioms A211384Rounding.tie_entry_own
