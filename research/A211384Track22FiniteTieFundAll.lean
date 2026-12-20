import A211384Track22FiniteTieFundStep

/-!
# Exact factorization of the loss after a partial payment
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieUnpaid (p x b i : Nat) :=
  0< i ∧ i<x ∧ i∣x ∧ ¬a (p*i)∣b

def tieUnpaid (p x b : Nat) : List Nat :=
  (List.range x).filter (fun i => decide (0< i ∧ i<x ∧ i∣x ∧ ¬a (p*i)∣b))

theorem tie_unpaid_iff : i∈tieUnpaid p x b ↔ TieUnpaid p x b i := by
  simp only [tieUnpaid,TieUnpaid,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun h=>h.2,fun h=>⟨h.2.1,h⟩⟩

theorem tie_unpaid_order : (tieUnpaid p x b).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem tie_fund_all (hp : IsPrime p) (hx : 0<x) (hb : a x∣b) :
    tieFund p b (tieUnpaid p x b)∣y ↔ b∣y ∧ modulus (p*x)∣y := by
  have hp' := hp.large
  rw [tie_fund_dvd (by omega : 0<p) (fun _ h=>(tie_unpaid_iff.mp h).1)]
  constructor
  · rintro ⟨hh,hl⟩
    refine ⟨hh,tie_fund_mod hp hx (Nat.dvd_trans hb hh) ?_⟩
    intro i hi he hd
    by_cases hv : a (p*i)∣b
    · exact Nat.dvd_trans hv hh
    exact hl i (tie_unpaid_iff.mpr ⟨hi,he,hd,hv⟩)
  rintro ⟨hh,hl⟩
  refine ⟨hh,?_⟩
  intro i hi
  obtain ⟨hi,he,hd,_⟩ := tie_unpaid_iff.mp hi
  exact Nat.dvd_trans (((part_spec ..).mp (Nat.dvd_refl _)) _ (Nat.mul_pos (by omega) hi)
    (Nat.mul_lt_mul_of_pos_left he (by omega)) (Nat.mul_dvd_mul_left p hd)) hl

theorem tie_fund_exact (hp : IsPrime p) (hx : 0<x) (hm : a (p*x)=modulus (p*x)) :
    tieFund p (b*a x) (tieUnpaid p x (b*a x))=residual (Q p x) b*(b*a x) := by
  have hh := tie_fund_all (y:=tieFund p (b*a x) (tieUnpaid p x (b*a x))) (b:=b*a x) hp hx (Nat.dvd_mul_left ..)
  have hi := hp.large
  have hv := q_pos (by omega : 0<p) hx
  apply Nat.dvd_antisymm
  · rw [tie_fund_all hp hx (Nat.dvd_mul_left ..),←hm,←quot]
    refine ⟨Nat.dvd_mul_left ..,?_⟩
    rw [←Nat.mul_assoc]
    exact Nat.mul_dvd_mul_right ((residual_spec hv).mp (Nat.dvd_refl _)) _
  obtain ⟨⟨k,hk⟩,hd⟩ := hh.mp (Nat.dvd_refl _)
  rw [hk,Nat.mul_comm _ k,←hm,←quot,←Nat.mul_assoc] at hd
  rw [hk,Nat.mul_comm _ k]
  exact Nat.mul_dvd_mul_right ((residual_spec hv).mpr
    (Nat.dvd_of_mul_dvd_mul_right (positive hx) hd)) _

end A211384Rounding
#print axioms A211384Rounding.tie_unpaid_iff
#print axioms A211384Rounding.tie_unpaid_order
#print axioms A211384Rounding.tie_fund_all
#print axioms A211384Rounding.tie_fund_exact
