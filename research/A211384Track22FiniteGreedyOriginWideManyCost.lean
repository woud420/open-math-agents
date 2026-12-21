import A211384Track22FiniteGreedyOriginWideMany

/-!
# Trimming all small triple intersections at an individual row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L : Finset Nat}

def originManyPart (z r s t : Nat) :=
  if 0<Nat.gcd (Nat.gcd r s) t ∧ Nat.gcd (Nat.gcd r s) t<z then
    a (Nat.gcd (Nat.gcd r s) t) else 1

def originManyCost (L : Finset Nat) (z r : Nat) :=
  ∏ s∈L,∏ t∈L,originManyPart z r s t

theorem origin_many_part (hz : 1<z) (r s t : Nat) :
    0<originManyPart z r s t ∧ originManyPart z r s t≤a (z-1) := by
  unfold originManyPart
  split
  · rename_i hh
    exact ⟨positive hh.1,term_mono (by omega)⟩
  exact ⟨Nat.one_pos,positive (by omega)⟩

theorem origin_many_cost (hz : 1<z) (L : Finset Nat) (r : Nat) :
    0<originManyCost L z r ∧ originManyCost L z r≤a (z-1)^(L.card*L.card) := by
  constructor
  · exact Finset.prod_pos fun _ _=>Finset.prod_pos fun _ _=>(origin_many_part hz _ _ _).1
  rw [Nat.pow_mul]
  apply Finset.prod_le_pow_card
  intro s hs
  exact Finset.prod_le_pow_card _ _ _ fun _ _=>(origin_many_part hz _ _ _).2

theorem OriginRowFrame.charge (o : OriginRowFrame p z u i L)
    (hr : r∈L) (hs : s∈L) (ht : t∈L) (hrs : r≠s) (hrt : r≠t) (hst : s≠t)
    (hd : d∣r) (he : d∣s) (hf : d∣t) :
    a d∣originManyCost L z r := by
  have h₁ := o.three _ hr _ hs _ ht hrs hrt hst
  have h₂ := Nat.gcd_pos_of_pos_left t (Nat.gcd_pos_of_pos_left s (o.row _ hr).1)
  apply Nat.dvd_trans _ (Finset.dvd_prod_of_mem (fun s=>∏ t∈L,originManyPart z r s t) hs)
  apply Nat.dvd_trans _ (Finset.dvd_prod_of_mem (originManyPart z r s) ht)
  rw [originManyPart,if_pos ⟨h₂,h₁⟩]
  exact divides (Nat.dvd_gcd (Nat.dvd_gcd hd he) hf)

end A211384Rounding
#print axioms A211384Rounding.origin_many_part
#print axioms A211384Rounding.origin_many_cost
#print axioms A211384Rounding.OriginRowFrame.charge
