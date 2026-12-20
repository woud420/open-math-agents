import A211384Track22FiniteGreedyOriginCapture

/-!
# The exact retained product along a prime direction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originColumn (b p i : Nat) := ∏ j∈originRows p i,originPure b (p*j)
def originStem (b p i : Nat) := ∏ j∈(originRows p i).erase i,originPure b (p*j)

theorem origin_column_eq (hp : IsPrime p) (hi : 0< i) (b : Nat) :
    originColumn b p i*originClean b i=originClean b (p*i) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hu := Nat.mul_pos hp' hi
  rw [←origin_pure_product (Nat.dvd_mul_left i p) hu]
  apply congrArg (· * originClean b i)
  refine Finset.prod_bij (fun j _=>p*j) ?_ ?_ ?_ (fun _ _=>rfl)
  · intro j hj
    obtain ⟨hd,hn⟩ := (origin_rows_iff hi).mp hj
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ hd,hu.ne'⟩,?_⟩
    intro hh
    exact hn ((Nat.dvd_div_iff_mul_dvd hd).mpr (by rw [Nat.mul_comm];exact (Nat.mem_divisors.mp hh).1))
  · exact fun _ _ _ _ he=>Nat.mul_left_cancel hp' he
  intro u hu'
  obtain ⟨hu',hn⟩ := Finset.mem_sdiff.mp hu'
  obtain ⟨x,hx⟩ := (Nat.mem_divisors.mp hu').1
  have hn' : ¬p∣x := by
    rintro ⟨k,hk⟩
    rw [hk,Nat.mul_left_comm] at hx
    exact hn (Nat.mem_divisors.mpr ⟨⟨k,Nat.mul_left_cancel hp' hx⟩,hi.ne'⟩)
  have hv : x∣i := (hp.coprime_of_not_dvd hn').symm.dvd_of_dvd_mul_left
    (show x∣p*i by rw [hx];exact Nat.dvd_mul_left ..)
  obtain ⟨j,hj⟩ := hv
  have hx' := Nat.pos_of_dvd_of_pos (show x∣i from ⟨j,hj⟩) hi
  have hd : j∣i := by rw [hj];exact Nat.dvd_mul_left ..
  refine ⟨j,(origin_rows_iff hi).mpr ⟨hd,?_⟩,?_⟩
  · rw [hj,Nat.mul_div_cancel _ (Nat.pos_of_dvd_of_pos hd hi)]
    exact hn'
  apply Nat.eq_of_mul_eq_mul_right hx'
  rw [←hx,hj,Nat.mul_assoc,Nat.mul_comm j x]

theorem origin_stem_eq (hp : IsPrime p) (hi : 0< i) (b : Nat) :
    originStem b p i*originClean b i=originTrunk b (p*i) := by
  have h₁ := Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi
  have h₂ : originPure b (p*i)*originStem b p i=originColumn b p i :=
    Finset.mul_prod_erase _ (fun j=>originPure b (p*j)) (origin_rows_self hp.large hi)
  apply Nat.eq_of_mul_eq_mul_left (origin_pure_pos h₁ b)
  rw [←Nat.mul_assoc,h₂,origin_column_eq hp hi,origin_clean_eq h₁]

end A211384Rounding
#print axioms A211384Rounding.origin_column_eq
#print axioms A211384Rounding.origin_stem_eq
