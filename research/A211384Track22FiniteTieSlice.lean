import A211384Track22FiniteTieLiftPeak

/-!
# The uncovered divisors of a deletion pay its exclusive contribution
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def tieGreedy (p : Nat) (l : List Nat) := (l.map (fun i=>multiplier (p*i))).prod

def tieSlice (p d b : Nat) :=
  ((List.range (d+1)).filter (fun i=>decide (0< i ∧ i∣d ∧ ¬a (p*i)∣b))).reverse

theorem tie_slice_iff (hd : 0<d) : i∈tieSlice p d b ↔ 0< i ∧ i∣d ∧ ¬a (p*i)∣b := by
  rw [tieSlice,List.mem_reverse,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · exact fun h=>h.2
  rintro h
  exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hd h.2.1),h⟩

theorem tie_greedy_dvd (hp : IsPrime p) (ho : l.Pairwise (· > ·))
    (hl : ∀ i∈l, 0< i ∧ a i∣b)
    (he : ∀ i∈l, ∀ j, 0<j → j< i → j∣i → j∈l ∨ a (p*j)∣b) :
    tieFund p b l∣tieGreedy p l*b := by
  have hp' := hp.large
  induction l with
  | nil => exact Nat.dvd_mul_left ..
  | cons d l ih =>
    obtain ⟨⟨hd,hb⟩,ht⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ho,hl⟩ := List.pairwise_cons.mp ho
    obtain ⟨he,hy⟩ := List.forall_mem_cons.mp he
    have hh := tie_fund_base (b:=b) (by omega : 0<p) (fun i hi=>(ht i hi).1)
    have hf : ∀ j, 0<j → j<d → j∣d → a (p*j)∣tieFund p b l := by
      intro j hj hv hu
      rcases he j hj hv hu with hi|hi
      · exact hh.2 j ((List.mem_cons.mp hi).resolve_left (by omega))
      exact Nat.dvd_trans hi hh.1
    rw [tieFund,show tieGreedy p (d::l)=multiplier (p*d)*tieGreedy p l by
      simp [tieGreedy],Nat.mul_assoc]
    refine Nat.mul_dvd_mul (tie_fund_charge hp hd (Nat.dvd_trans hb hh.1) hf)
      (ih hl ht ?_)
    intro i hi j hj hv hu
    have := ho i hi
    exact (hy i hi j hj hv hu).imp_left (fun h=>(List.mem_cons.mp h).resolve_left (by omega))

theorem tie_slice_dvd (hp : IsPrime p) (hd : 0<d) (hb : a d∣b) :
    residual (a (p*d)) b∣tieGreedy p (tieSlice p d b) := by
  have hp' := hp.large
  have hh := positive (Nat.mul_pos (by omega : 0<p) hd)
  apply (residual_spec hh).mpr
  by_cases he : a (p*d)∣b
  · exact Nat.dvd_trans he (Nat.dvd_mul_left ..)
  have hl : ∀ i∈tieSlice p d b, 0< i ∧ a i∣b := by
    intro i hi
    obtain ⟨hi,hv,_⟩ := (tie_slice_iff hd).mp hi
    exact ⟨hi,Nat.dvd_trans (divides hv) hb⟩
  have ho : (tieSlice p d b).Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (List.pairwise_lt_range.filter _)
  have ht := tie_fund_base (b:=b) (by omega : 0<p) (fun i hi=>(hl i hi).1)
  apply Nat.dvd_trans (ht.2 d ((tie_slice_iff hd).mpr ⟨hd,Nat.dvd_refl _,he⟩))
  apply tie_greedy_dvd hp ho hl
  intro i hi j hj _ hu
  by_cases ha : a (p*j)∣b
  · exact .inr ha
  exact .inl ((tie_slice_iff hd).mpr ⟨hj,Nat.dvd_trans hu
    ((tie_slice_iff hd).mp hi).2.1,ha⟩)

end A211384Rounding
#print axioms A211384Rounding.tie_slice_iff
#print axioms A211384Rounding.tie_greedy_dvd
#print axioms A211384Rounding.tie_slice_dvd
