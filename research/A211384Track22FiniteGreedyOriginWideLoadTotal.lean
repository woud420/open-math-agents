import A211384Track22FiniteGreedyOriginWideLoadColumn

/-!
# Averaging forbidden multiplier charges over the row family
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K L T : Finset Nat}

theorem OriginRowFrame.total (o : OriginRowFrame p z u i L) (h : Peak p p z)
    (hr : ∀ r∈K,1<r ∧ r∣z ∧ 2*p+1≤r*r)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hL : L=K.image (fun r=>p*p*z/r)) (T : Finset Nat) :
    (∏ r∈L,originLoad z T r)≤a (z-1)^(12*T.card) := by
  rw [Nat.pow_mul,←Finset.prod_const]
  unfold originLoad
  rw [Finset.prod_comm]
  exact Finset.prod_le_prod' fun d _=>o.column h hr he hL d

theorem origin_load_good (hz : 27≤z)
    (ht : (∏ r∈L,originLoad z T r)≤a (z-1)^(12*T.card))
    (hl : 2*T.card+2<L.card) :
    2<(L.filter (fun r=>originLoad z T r<a (z-1)^6)).card := by
  let f := fun r=>originLoad z T r<a (z-1)^6
  have h₁ := Finset.card_filter_add_card_filter_not (s:=L) f
  by_contra! hh
  change (L.filter f).card≤2 at hh
  have h₂ : 2*T.card<(L.filter (fun r=>¬f r)).card := by omega
  have h₃ : 1<a (z-1) := by have := step_base_size (by omega : 26≤z);omega
  have h₄ := Finset.prod_pos (s:=L.filter f) (f:=originLoad z T)
    (fun _ _=>origin_load_pos (by omega : 1<z) _ _)
  rw [←Finset.prod_filter_mul_prod_filter_not _ f] at ht
  have h₅ := le_trans (Nat.le_mul_of_pos_left _ h₄) ht
  have h₆ := Finset.prod_le_prod' (s:=L.filter (fun r=>¬f r))
    (f:=fun _=>a (z-1)^6) (g:=originLoad z T)
    (fun _ hr=>Nat.le_of_not_lt (Finset.mem_filter.mp hr).2)
  rw [Finset.prod_const,←Nat.pow_mul] at h₆
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_right h₃ (by omega :
    12*T.card<6*(L.filter (fun r=>¬f r)).card)) (le_trans h₆ h₅)

end A211384Rounding
#print axioms A211384Rounding.OriginRowFrame.total
#print axioms A211384Rounding.origin_load_good
