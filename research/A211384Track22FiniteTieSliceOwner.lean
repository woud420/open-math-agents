import A211384Track22FiniteTieSliceAssign

/-!
# The first unpaid increment at each indispensable deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_log_drop (hi : 0< i) (hl : i<j) (hd : i∣j) : i.log2<j.log2 := by
  obtain ⟨r,d,hr,he,hv⟩ := prime_deletion hl hd
  have hh := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0<r*d)) hv
  have hm := Nat.mul_le_mul_right d hr.large
  have ht := five_log_mono (by omega : 0<2*i) (by omega : 2*i≤j)
  apply Nat.lt_of_lt_of_le _ ht
  by_contra! hc
  have hw := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.succ_le_succ hc)) (Nat.le_of_eq (Nat.pow_succ' ..))
  exact Nat.not_lt_of_ge (Nat.le_trans hw (Nat.mul_le_mul_left _
    (Nat.log2_self_le (by omega)))) Nat.lt_log2_self

theorem TieAssignment.owner (h : TieAssignment p x b l) (hp : IsPrime p)
    (hd : d∈l) :
    ∃ i, 0< i ∧ i<x ∧ i∣x ∧
      (∀ j∈l, j≠d → ¬i∣j) ∧
      ¬tieAt p x i∣b^(i.log2+1)*tieExcept (tieAt p x) l d ∧
      ∀ j, 0<j → j< i → j∣i → tieAt p x j∣b^i.log2*tieExcept (tieAt p x) l d := by
  have hp' := hp.large
  let m := l.filter (· != d)
  have hh : ¬TieAssign p x b m := fun he=>
    Nat.not_lt_of_le (h.least _ (h.sorted.filter _)
      (fun _ hi=>h.deleted _ (List.mem_filter.mp hi).1) he) (tie_filter_short hd)
  unfold TieAssign at hh
  push Not at hh
  obtain ⟨i,⟨hi,he,hv,hn⟩,hs⟩ := least_of_exists hh
  have h₁ : ∀ j∈l, j≠d → ¬i∣j := by
    intro j hj he' ht
    apply hn
    apply Nat.dvd_trans (tie_at_mono (by omega : 0<p) hi ht)
    exact Nat.dvd_trans ((tie_join_dvd _).mp (Nat.dvd_refl _) j
      (List.mem_filter.mpr ⟨hj,by simp [he']⟩)) (Nat.dvd_mul_left ..)
  refine ⟨i,hi,he,hv,h₁,hn,?_⟩
  intro j hj hl hd
  have hg : tieAt p x j∣b^(j.log2+1)*tieExcept (tieAt p x) l d :=
    Classical.byContradiction (fun hg=>hs j hl ⟨hj,by omega,Nat.dvd_trans hd hv,hg⟩)
  exact Nat.dvd_trans hg (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow b (tie_log_drop hj hl hd)) _)

end A211384Rounding
#print axioms A211384Rounding.tie_log_drop
#print axioms A211384Rounding.TieAssignment.owner
