import A211384Track22FiniteTieLiftScale

/-!
# Common quotient factors in the weight of every deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def tieTax (x k b : Nat) (l : List Nat) := (tiePrimes x l)^k*b^l.length

theorem tie_tax_filter (x k b : Nat) (ho : l.Pairwise (· > ·)) (hd : d∈l) :
    tieTax x k b l=(x/d)^k*b*tieTax x k b (l.filter (· != d)) := by
  have hv : l.length=(l.filter (· != d)).length+1 := by
    induction l with
    | nil => contradiction
    | cons i l ih =>
      obtain ⟨hi,ho⟩ := List.pairwise_cons.mp ho
      by_cases he : i=d
      · subst i
        have hv : l.filter (· != d)=l :=
          List.filter_eq_self.mpr (fun j hj=>by have := hi _ hj;simp [show j≠d by omega])
        simp [hv]
      rw [List.filter_cons,if_pos (by simp [he]),List.length_cons,List.length_cons]
      exact congrArg (·+1) (ih ho ((List.mem_cons.mp hd).resolve_left (Ne.symm he)))
  rw [tieTax,tieTax,tie_primes_filter x ho hd,Nat.mul_pow,hv,Nat.pow_succ]
  ac_rfl

structure TieLift (x y k b t : Nat) (f : Nat → Nat) (l : List Nat) : Prop where
  sorted : l.Pairwise (· > ·)
  deleted : ∀ d∈l, Removed 2 x d
  ready : y*tieTax x k b l≤x^k*b^t*tieJoin f l
  least : ∀ m : List Nat, m.Pairwise (· > ·) →
    (∀ d∈m, Removed 2 x d) → y*tieTax x k b m≤x^k*b^t*tieJoin f m → l.length≤m.length

theorem TieLift.excess {f : Nat → Nat} (h : TieLift x y k b t f l) (hx : 0<x)
    (hb : 0<b) (hf : 0<f d) (hd : d∈l) :
    (x/d)^k*b<tieMargin f l d := by
  by_contra! hh
  have hs := h.sorted.filter (fun i=>i != d)
  have hl := h.ready
  rw [tie_tax_filter x k b h.sorted hd,
    tie_join_scale f hd hf,Nat.mul_left_comm y,Nat.mul_left_comm (x^k*b^t)] at hl
  have h₁ := Nat.le_trans hl (Nat.mul_le_mul_right _ hh)
  have h₂ : 0<x/d := Nat.div_pos (Nat.le_of_dvd hx (h.deleted d hd).dvd)
    (Nat.pos_of_dvd_of_pos (h.deleted d hd).dvd hx)
  exact Nat.not_lt_of_le (h.least _ hs (fun _ hj=>h.deleted _ (List.mem_filter.mp hj).1)
    (Nat.le_of_mul_le_mul_left h₁ (Nat.mul_pos (Nat.pow_pos h₂) hb))) (tie_filter_short hd)

theorem TieLift.product {f : Nat → Nat} (h : TieLift x y k b t f l)
    (hx : 0<x) (hb : 0<b) (hf : ∀ d, 0<f d) :
    y≤x^k*b^t*(l.map f).prod := by
  have hp : 0<tiePrimes x l := Nat.pos_of_dvd_of_pos
    (tie_primes_divide hx h.sorted h.deleted (fun _ hd=>Nat.div_dvd_of_dvd (h.deleted _ hd).dvd)) hx
  have hv : 0<(l.map f).prod := by
    clear h hp
    induction l with
    | nil => exact Nat.zero_lt_one
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons]
      exact Nat.mul_pos (hf i) ih
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hb)))
    (Nat.le_trans h.ready (Nat.mul_le_mul_left _ (Nat.le_of_dvd hv (tie_join_dvd_product _))))

end A211384Rounding
#print axioms A211384Rounding.tie_tax_filter
#print axioms A211384Rounding.TieLift.excess
#print axioms A211384Rounding.TieLift.product
