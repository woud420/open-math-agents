import A211384Track22FiniteGreedyOriginBlocPrice

/-!
# Pairwise coprime private contributions after removing the new obligation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D C W : Nat → Nat}
def originDelta (D : Nat → Nat) (l : Finset Nat) (i : Nat) := residual (D i) ((l.erase i).lcm D)
def originTag (D C : Nat → Nat) (l : Finset Nat) (i : Nat) :=
  residual (originDelta D l i) (originDelta C l i)
def originRear (D C : Nat → Nat) (l : Finset Nat) (i : Nat) :=
  (l.erase i).lcm D * originDelta C l i

theorem origin_tag_eq (hd : 0<D i) (C : Nat → Nat) (l : Finset Nat) :
    originTag D C l i = residual (D i) (originRear D C l i) :=
  (residual_cancel hd).symm

theorem OriginLeast.tag (h : OriginLeast D C W w l) (hi : i∈l) (hl : 2≤l.card)
    (hd : 0<l.lcm D) (hc : 0<l.lcm C) : W i < originTag D C l i := by
  have hv := (h.row hi hl hd hc).1
  change W i*originDelta C l i<originDelta D l i at hv
  have ht : 0<originDelta C l i := Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) hc)
  apply Nat.lt_of_mul_lt_mul_right (a:=Nat.gcd (originDelta D l i) (originDelta C l i))
  rw [originTag,residual_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.gcd_le_right _ ht)) hv

theorem origin_tag_pair (hd : 0<l.lcm D) (hi : i∈l) (hj : j∈l) (hne : i≠j)
    (C : Nat → Nat) : Nat.Coprime (originTag D C l i) (originTag D C l j) := by
  have hv := Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) hd
  have hu := Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hj) hd
  have hit : originTag D C l i ∣ residual (D i) (D j) := by
    apply Nat.dvd_trans (residual_dvd ..)
    exact corner_restrict hv hv (Nat.dvd_refl _)
      (Finset.dvd_lcm (f:=D) (Finset.mem_erase.mpr ⟨hne.symm,hj⟩))
  have hjt : originTag D C l j ∣ D j / Nat.gcd (D i) (D j) := by
    rw [Nat.gcd_comm]
    apply Nat.dvd_trans (residual_dvd ..)
    exact corner_restrict hu hu (Nat.dvd_refl _)
      (Finset.dvd_lcm (f:=D) (Finset.mem_erase.mpr ⟨hne,hi⟩))
  exact Nat.Coprime.of_dvd_left hit (Nat.Coprime.of_dvd_right hjt
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hv)))

theorem origin_tag_cancel (hd : 0<D i) (l : Finset Nat) (he : D i∣x*C i) :
    originTag D C l i ∣ x*Nat.gcd (C i) ((l.erase i).lcm C) := by
  rw [origin_tag_eq hd,residual_spec hd]
  apply Nat.dvd_trans he
  rw [originRear,originDelta,Nat.mul_comm _ (residual ..),←Nat.mul_assoc,
    Nat.mul_assoc x, Nat.mul_comm (Nat.gcd ..),residual_mul]
  exact Nat.dvd_mul_right ..

end A211384Rounding
#print axioms A211384Rounding.OriginLeast.tag
#print axioms A211384Rounding.origin_tag_pair
#print axioms A211384Rounding.origin_tag_cancel
