import A211384Track22FiniteTieCutCross

/-!
# Optimizing the fraction of the shared divisor recovered per deleted prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def TieWeightOK (x y k : Nat) (f : Nat → Nat) (l : List Nat) :=
  y*(tiePrimes x l)^k≤x^k*tieJoin f l

structure TieCut (x y k : Nat) (f : Nat → Nat) (l : List Nat) : Prop where
  sorted : l.Pairwise (· > ·)
  deleted : ∀ d∈l, Removed 2 x d
  ready : TieWeightOK x y k f l
  least : ∀ m : List Nat, m.Pairwise (· > ·) →
    (∀ d∈m, Removed 2 x d) → TieWeightOK x y k f m → l.length≤m.length

theorem tie_cut_exists (hx : 0<x) (hm : a (2*x)=modulus (2*x)) (q k : Nat) :
    ∃ l, TieCut x (tieShare 2 q x) k (tieCost 2 q x) l := by
  let y := tieShare 2 q x
  let f := tieCost 2 q x
  let R := fun i => ∃ l : List Nat, l.length=i ∧ l.Pairwise (· > ·) ∧
    (∀ d∈l, Removed 2 x d) ∧ TieWeightOK x y k f l
  obtain ⟨l,hl⟩ := tie_basis_exists twoPrime hx hm (Q 2 x/y)
  have ho : l.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hl.sorted
  have hd : ∀ d∈l.reverse, Removed 2 x d := fun d h=>hl.deleted d (List.mem_reverse.mp h)
  have hv : y∣tieJoin f l.reverse := by
    apply (hl.cost_lcm (by decide) hx).mpr
    exact fun d h=>(tie_join_dvd f).mp (Nat.dvd_refl _) _ (List.mem_reverse.mpr h)
  have hp : 0<tieJoin f l.reverse := tie_join_pos _ fun _ _=>tie_cost_pos (by decide) hx
  have he : ∃ i, R i := by
    refine ⟨_,l.reverse,rfl,ho,hd,?_⟩
    rw [TieWeightOK,Nat.mul_comm y]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (tie_primes_bound hx ho hd) k)
      (Nat.le_of_dvd hp hv)
  obtain ⟨_,⟨m,rfl,h₁,h₂,h₃⟩,h₄⟩ := least_of_exists he
  exact ⟨m,h₁,h₂,h₃,fun w hw hv hc=>Nat.le_of_not_lt (fun hh=>
    h₄ _ hh ⟨w,rfl,hw,hv,hc⟩)⟩

theorem tie_primes_filter (x : Nat) (ho : l.Pairwise (· > ·)) (hd : d∈l) :
    tiePrimes x l=x/d*tiePrimes x (l.filter (· != d)) := by
  unfold tiePrimes
  induction l with
  | nil => contradiction
  | cons i l ih =>
    obtain ⟨hi,ho⟩ := List.pairwise_cons.mp ho
    by_cases he : i=d
    · subst i
      have hv : l.filter (· != d)=l :=
        List.filter_eq_self.mpr (fun j hj=>by have := hi _ hj;simp [show j≠d by omega])
      simp [hv]
    rw [List.filter_cons,if_pos (by simp [he]),List.map_cons,List.prod_cons,List.map_cons,
      List.prod_cons,ih ho ((List.mem_cons.mp hd).resolve_left (Ne.symm he))]
    ac_rfl

theorem TieCut.excess {f : Nat → Nat} (h : TieCut x y k f l) (hx : 0<x)
    (hf : 0<f d) (hd : d∈l) :
    (x/d)^k<tieMargin f l d := by
  by_contra! hh
  have hs := h.sorted.filter (fun i=>i != d)
  have hl := h.ready
  rw [TieWeightOK,tie_primes_filter x h.sorted hd,Nat.mul_pow,
    tie_join_scale f hd hf,Nat.mul_left_comm y,Nat.mul_left_comm (x^k)] at hl
  have h₁ := Nat.le_trans hl (Nat.mul_le_mul_right _ hh)
  have h₂ : 0<x/d := Nat.div_pos (Nat.le_of_dvd hx (h.deleted d hd).dvd)
    (Nat.pos_of_dvd_of_pos (h.deleted d hd).dvd hx)
  exact Nat.not_lt_of_le (h.least _ hs (fun _ hj=>h.deleted _ (List.mem_filter.mp hj).1)
    (Nat.le_of_mul_le_mul_left h₁ (Nat.pow_pos h₂))) (tie_filter_short hd)

end A211384Rounding
#print axioms A211384Rounding.tie_cut_exists
#print axioms A211384Rounding.tie_primes_filter
#print axioms A211384Rounding.TieCut.excess
