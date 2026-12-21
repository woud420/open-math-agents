import A211384Track22FiniteGreedyOriginCapPeak

/-!
# A divisor on a retained row belongs to the new prime layer precisely when it is outside the old layer
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_edge_old (hp : IsPrime p) (hz : 0<z) (hi : i∈originCaps p z)
    (hd : u∣p*q*i) (he : u∣q*z) : u∣q*i := by
  have hv := (origin_caps_iff hz).mp hi
  have hx : u∣(z/i)*(q*i) := by rw [Nat.mul_left_comm,hv.1.1.complement.2.2];exact he
  rw [Nat.mul_assoc] at hd
  have hh := Nat.dvd_gcd hd hx
  rw [Nat.gcd_mul_right,(hp.coprime_of_not_dvd hv.2).gcd_eq_one,Nat.one_mul] at hh
  exact hh

theorem origin_edge_iff (hp : IsPrime p) (hq : 0<q) (hz : 0<z) (hl : l⊆originCaps p z)
    (hi : i∈l) : u∈originTill q l i ↔ u∈originTill (p*q) l i ∧ u∣q*z := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hv : ∀ j∈l,0<j := fun _ hj=>((origin_caps_iff hz).mp (hl hj)).1.1.1
  rw [origin_till_iff hq hv hi,origin_till_iff (Nat.mul_pos hp' hq) hv hi]
  constructor
  · rintro ⟨hu,hn⟩
    have hd := Nat.dvd_trans hu (Nat.mul_dvd_mul_left q ((origin_caps_iff hz).mp (hl hi)).1.1.2.2)
    refine ⟨⟨by rw [Nat.mul_assoc];exact Nat.dvd_mul_left_of_dvd hu _,?_⟩,hd⟩
    exact fun j hj he hh=>hn j hj he (origin_edge_old hp hz (hl hj) hh hd)
  rintro ⟨⟨hu,hn⟩,hd⟩
  exact ⟨origin_edge_old hp hz (hl hi) hu hd,fun j hj he hh=>
    hn j hj he (by rw [Nat.mul_assoc];exact Nat.dvd_mul_left_of_dvd hh _)⟩

theorem origin_edge_sub (hp : IsPrime p) (hq : 0<q) (hz : 0<z) (hl : l⊆originCaps p z)
    (hi : i∈l) : originTill q l i ⊆ originTill (p*q) l i :=
  fun _ hu=>((origin_edge_iff hp hq hz hl hi).mp hu).1

theorem origin_edge_disjoint (hq : 0<q) (hv : ∀ j∈l,0<j) (hi : i∈l) (hj : j∈l)
    (he : i≠j) : Disjoint (originTill q l i) (originTill q l j) := by
  apply Finset.disjoint_left.mpr
  exact fun _ hu hw=>((origin_till_iff hq hv hi).mp hu).2 j hj he.symm
    ((origin_till_iff hq hv hj).mp hw).1

end A211384Rounding
#print axioms A211384Rounding.origin_edge_iff
#print axioms A211384Rounding.origin_edge_sub
#print axioms A211384Rounding.origin_edge_disjoint
