import A211384Track22FiniteTieFundPolynomial

/-!
# The polynomial obstruction for a binary peak with arbitrarily many prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_cost_bound (hp : 1<p) (hq : 1<q) (hx : 0<x) (hd : Removed p x d) :
    tieCost p q x d≤Q p d := by
  obtain ⟨r,hr,_,rfl⟩ := hd
  have hv := Nat.pos_of_mul_pos_left hx
  exact Nat.le_of_dvd (q_pos (by omega) hv) (Nat.dvd_trans
    (tie_cost_delete hp hq hr.large hv) (residual_dvd ..))

theorem tie_cost_positive (hp : 0<p) (hx : 0<x) :
    0<(l.map (tieCost p q x)).prod := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons d l ih =>
    rw [List.map_cons,List.prod_cons]
    exact Nat.mul_pos (Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (Nat.pos_of_dvd_of_pos (tie_share_dvd p q x).1 (q_pos hp hx))) ih

theorem TieBasis.poly_cluster (h : TieBasis 2 x (Q 2 x/tieShare 2 q x) l)
    (hh : Prior n) (hw : TieScale n x k) (hq : 1<q) (hc : ¬IsPrime x)
    (hu : a (x-1)<3*tieShare 2 q x) :
    TieCluster x (tieBigCost x k (tieCost 2 q x) l.reverse) := by
  have hx := hw.1
  have hv := Nat.le_of_dvd (tie_cost_positive (by decide : 0<2) (by omega : 0<x))
    (h.cost_product (by decide) (by omega))
  by_contra! he
  have hl : ∀ d∈l.reverse, Removed 2 x d := fun d hd=>h.deleted d (List.mem_reverse.mp hd)
  have ht := hh.tie_poly_sparse hw hc _ (List.pairwise_reverse.mpr h.sorted)
    hl (fun _ hd=>tie_cost_bound (by decide) hq (by omega) (hl _ hd)) he
  rw [List.map_reverse,List.prod_reverse] at ht
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ hv) ht) hu

def TieHeavy (x q k : Nat) := ∃ l : List Nat,
  TieBasis 2 x (Q 2 x/tieShare 2 q x) l ∧
  TieCluster x (tieBigCost x k (tieCost 2 q x) l.reverse)

theorem tie_peak_poly (k : Nat) :
    ∃ w, ∀ q x, Peak 2 q x → w≤x →
      (test 2 q x).oneSided (a (x-1)+2) →
      (test 2 q x).fits (a (x-1)+2) →
      a (x-1)<3*(slots 2 q x+1) → TieHeavy x q k := by
  obtain ⟨w,hw⟩ := tie_scale_uniform k
  refine ⟨w+26,?_⟩
  intro q x h hx hs hf hh
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left x (by omega : 0<2*q)
  have hc : ¬IsPrime x := by
    intro hp
    have := h.step_strict (by omega) (by omega) hs hf
    rw [prime_step hp (by omega)] at this
    have := positive (by omega : 0<x-1)
    omega
  obtain ⟨l,hl⟩ := tie_basis_exists twoPrime (by omega : 0<x)
    (h.step_resets (by omega) (by omega) hs hf).2.1 (Q 2 x/tieShare 2 q x)
  have ht := tie_share_slots (by decide : 1<2) hq (by omega : 0<x)
  exact ⟨l,hl,hl.poly_cluster h.before (hw _ _ h.before (by omega) hn) hq hc (by omega)⟩

theorem tie_peak_poly_descent (k : Nat) :
    ∃ w, ∀ q x, Peak 2 q x → w≤x → ¬Nat.Prime x →
      (test 2 q x).oneSided (a (x-1)+2) →
      a (x-1)<3*(slots 2 q x+1) → ¬TieHeavy x q k →
      FailedComposite 2 q x ∧ Earlier (2*q*x) := by
  obtain ⟨w,hw⟩ := tie_peak_poly k
  refine ⟨w+26,?_⟩
  intro q x h hx hc hs hh he
  exact h.test_descent (by omega) hc (fun hf=>he (hw q x h (by omega) hs hf hh))

end A211384Rounding
#print axioms A211384Rounding.tie_cost_bound
#print axioms A211384Rounding.tie_cost_positive
#print axioms A211384Rounding.TieBasis.poly_cluster
#print axioms A211384Rounding.tie_peak_poly
#print axioms A211384Rounding.tie_peak_poly_descent
