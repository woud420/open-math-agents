import A211384Track22FiniteGreedyOriginRawPay

/-!
# Divisor-column identities for actual retained multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_raw_product (hd : i∣j) (hj : 0<j) (b : Nat) :
    (∏ u∈j.divisors \ i.divisors,originRaw b u) * originRawClean b i = originRawClean b j :=
  Finset.prod_sdiff (Nat.divisors_subset_of_dvd hj.ne' hd)


def originRawColumn (b p i : Nat) := ∏ j∈originRows p i,originRaw b (p*j)
def originRawStem (b p i : Nat) := ∏ j∈(originRows p i).erase i,originRaw b (p*j)

theorem origin_raw_column_eq (hp : IsPrime p) (hi : 0< i) (b : Nat) :
    originRawColumn b p i*originRawClean b i=originRawClean b (p*i) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hu := Nat.mul_pos hp' hi
  rw [←origin_raw_product (Nat.dvd_mul_left i p) hu]
  apply congrArg (· * originRawClean b i)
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

theorem origin_raw_stem_eq (hp : IsPrime p) (hi : 0< i) (b : Nat) :
    originRawStem b p i*originRawClean b i=originRawTrunk b (p*i) := by
  have h₂ : originRaw b (p*i)*originRawStem b p i=originRawColumn b p i :=
    Finset.mul_prod_erase _ (fun j=>originRaw b (p*j)) (origin_rows_self hp.large hi)
  apply Nat.eq_of_mul_eq_mul_left (origin_raw_pos b (p*i))
  rw [←Nat.mul_assoc,h₂,origin_raw_column_eq hp hi,origin_raw_clean_eq (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi)]


def originRawLow (b p j : Nat) := originRaw b (p*j)
def originRawHigh (b p j : Nat) := originRaw b (p*(p*j))

theorem origin_raw_parallel_product (hp : IsPrime p) (hi : 0< i) (b : Nat) :
    originRawColumn b p (p*i) = ∏ j∈originRows p i,originRawHigh b p j := by
  rw [originRawColumn,origin_double_rows hp hi,Finset.prod_image]
  · rfl
  exact fun _ _ _ _ he=>Nat.mul_left_cancel (Nat.zero_lt_of_lt hp.large) he

theorem origin_raw_parallel_stem (hp : IsPrime p) (hi : 0< i) (b : Nat) :
    originRawStem b p (p*i) = ∏ j∈(originRows p i).erase i,originRawHigh b p j := by
  apply Nat.eq_of_mul_eq_mul_left (origin_raw_pos b (p*(p*i)))
  have h₁ : originRaw b (p*(p*i))*originRawStem b p (p*i)=originRawColumn b p (p*i) :=
    Finset.mul_prod_erase _ (fun j=>originRaw b (p*j)) (origin_rows_self hp.large (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi))
  rw [h₁,origin_raw_parallel_product hp hi]
  exact (Finset.mul_prod_erase _ (originRawHigh b p) (origin_rows_self hp.large hi)).symm

end A211384Rounding
#print axioms A211384Rounding.origin_raw_parallel_stem
#print axioms A211384Rounding.origin_raw_parallel_product
