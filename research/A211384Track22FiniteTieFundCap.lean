import A211384Track22FiniteTieFundAll

/-!
# Capping all unpaid charges by local step bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def TieChargeCap (p b i k : Nat) := ∀ w, b∣w →
   (∀ j, 0<j → j< i → j∣i → a (p*j)∣w) → residual (a (p*i)) w≤k

theorem tie_charge_cap (hp : IsPrime p) (hi : 0< i) (hb : a i∣b)
    (hu : multiplier (p*i)≤k) : TieChargeCap p b i k := by
  intro w hw he
  have hp' := hp.large
  exact Nat.le_trans (Nat.le_of_dvd (mul_pos_of_step (Nat.mul_pos (by omega : 0<p) hi))
    (tie_fund_charge hp hi (Nat.dvd_trans hb hw) he)) hu

theorem tie_fund_cap (hp : 0<p) (ho : l.Pairwise (· > ·)) (hl : ∀ i∈l, 0< i)
    (he : ∀ i∈l, ∀ j, 0<j → j< i → j∣i → j∈l ∨ a (p*j)∣b)
    (hc : ∀ i∈l, TieChargeCap p b i k) :
    tieFund p b l≤k^l.length*b := by
  induction l with
  | nil => simp [tieFund]
  | cons d l ih =>
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ho,hl⟩ := List.pairwise_cons.mp ho
    obtain ⟨he,hy⟩ := List.forall_mem_cons.mp he
    obtain ⟨hc,ha⟩ := List.forall_mem_cons.mp hc
    have hh := tie_fund_base (b:=b) hp ht
    have hf : ∀ j, 0<j → j<d → j∣d → a (p*j)∣tieFund p b l := by
      intro j hj hv hu
      rcases he j hj hv hu with hi|hi
      · exact hh.2 j ((List.mem_cons.mp hi).resolve_left (by omega))
      exact Nat.dvd_trans hi hh.1
    rw [tieFund,List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    refine Nat.mul_le_mul (hc _ hh.1 hf) (ih hl ht ?_ ha)
    intro i hi j hj hv hu
    have := ho i hi
    exact (hy i hi j hj hv hu).imp_left (fun h=>(List.mem_cons.mp h).resolve_left (by omega))

theorem tie_fund_limit (hp : IsPrime p) (hx : 0<x) (hb : 0<b)
    (hm : a (p*x)=modulus (p*x))
    (hc : ∀ i, TieUnpaid p x (b*a x) i → TieChargeCap p (b*a x) i k) :
    residual (Q p x) b≤k^(tieUnpaid p x (b*a x)).length := by
  have hp' := hp.large
  let l := tieUnpaid p x (b*a x)
  have h₁ : ∀ i, i∈l.reverse ↔ TieUnpaid p x (b*a x) i :=
    fun i=>List.mem_reverse.trans tie_unpaid_iff
  have h₂ : l.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr tie_unpaid_order
  have h₃ := tie_fund_cap (k:=k) (by omega : 0<p) h₂ (fun i hi=>((h₁ i).mp hi).1) (b:=b*a x)
  have h₄ : tieFund p (b*a x) l∣tieFund p (b*a x) l.reverse := by
    rw [tie_fund_dvd (by omega : 0<p) (fun _ hi=>(tie_unpaid_iff.mp hi).1)]
    have h₅ := tie_fund_base (b:=b*a x) (by omega : 0<p) (fun i hi=>((h₁ i).mp hi).1)
    exact ⟨h₅.1,fun i hi=>h₅.2 i (List.mem_reverse.mpr hi)⟩
  have h₆ := Nat.mul_pos hb (positive hx)
  have h₇ := Nat.le_of_dvd (tie_fund_pos (by omega : 0<p) h₆
    (fun i hi=>((h₁ i).mp hi).1)) h₄
  unfold l at h₇
  rw [tie_fund_exact hp hx hm] at h₇
  apply Nat.le_of_mul_le_mul_right _ h₆
  apply Nat.le_trans h₇
  rw [show (tieUnpaid p x (b*a x)).length=l.reverse.length by simp [l]]
  refine h₃ ?_ (fun i hi=>hc i ((h₁ i).mp hi))
  intro i hi j hj hv hu
  by_cases he : a (p*j)∣b*a x
  · exact .inr he
  obtain ⟨_,hh,hd,_⟩ := (h₁ i).mp hi
  exact .inl ((h₁ j).mpr ⟨hj,by omega,Nat.dvd_trans hu hd,he⟩)

end A211384Rounding
#print axioms A211384Rounding.tie_charge_cap
#print axioms A211384Rounding.tie_fund_cap
#print axioms A211384Rounding.tie_fund_limit
