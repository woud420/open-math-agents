import A211384Track22FiniteGreedyOriginProperCredit

/-!
# Rows with the full p part and their proper descendants
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originRows (p i : Nat) := i.divisors.filter (fun j=>¬p∣i/j)

theorem origin_rows_iff (hi : 0< i) :
    j∈originRows p i ↔ j∣i ∧ ¬p∣i/j := by simp [originRows,Nat.mem_divisors,hi.ne']

theorem origin_rows_pos (hj : j∈originRows p i) : 0<j :=
  Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hj).1).1
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp (Finset.mem_filter.mp hj).1).2)

theorem origin_rows_self (hp : 1<p) (hi : 0< i) : i∈originRows p i :=
  (origin_rows_iff hi).mpr ⟨Nat.dvd_refl _,by rw [Nat.div_self hi];exact fun hv=>Nat.ne_of_gt hp (Nat.eq_one_of_dvd_one hv)⟩

theorem origin_rows_child (hi : 0< i) (hu : u∣i)
    (hj : ¬p∣i/u) (hp : IsPrime p) : originRows p u⊆originRows p i := by
  have hu' := Nat.pos_of_dvd_of_pos hu hi
  intro j h
  have h₁ := origin_rows_pos h
  obtain ⟨h₂,h₃⟩ := (origin_rows_iff hu').mp h
  refine (origin_rows_iff hi).mpr ⟨Nat.dvd_trans h₂ hu,?_⟩
  have hv : i/j=i/u*(u/j) := by
    apply Nat.eq_of_mul_eq_mul_right h₁
    rw [Nat.div_mul_cancel (Nat.dvd_trans h₂ hu),Nat.mul_assoc,Nat.div_mul_cancel h₂,
      Nat.div_mul_cancel hu]
  rw [hv,(prime_iff.mp hp).dvd_mul]
  exact fun ht=>ht.elim hj h₃

theorem origin_rows_split (hp : IsPrime p) (hi : 0< i)
    (hd : u∣p*p*i) (hh : ¬u∣p*i) :
    ∃ j∈originRows p i,u=p*p*j := by
  obtain ⟨v,hv⟩ := hd
  have hp' := Nat.zero_lt_of_lt hp.large
  have hn : ¬p∣v := by
    rintro ⟨k,hk⟩
    rw [hk,Nat.mul_assoc,Nat.mul_left_comm u p] at hv
    exact hh ⟨k,Nat.mul_left_cancel hp' hv⟩
  have ht : v∣i := (hp.coprime_of_not_dvd hn).symm.dvd_of_dvd_mul_left
    ((hp.coprime_of_not_dvd hn).symm.dvd_of_dvd_mul_left
      (show v∣p*(p*i) from by rw [←Nat.mul_assoc,hv];exact Nat.dvd_mul_left ..))
  obtain ⟨j,hj⟩ := ht
  have hv' : 0<v := Nat.pos_of_dvd_of_pos ⟨j,hj⟩ hi
  have hj' := Nat.pos_of_dvd_of_pos (show j∣i by rw [hj];exact Nat.dvd_mul_left ..) hi
  refine ⟨j,(origin_rows_iff hi).mpr ⟨by rw [hj];exact Nat.dvd_mul_left ..,?_⟩,?_⟩
  · rwa [hj,Nat.mul_div_cancel _ hj']
  apply Nat.eq_of_mul_eq_mul_right hv'
  rw [←hv,hj,Nat.mul_assoc (p*p),Nat.mul_comm j v]

end A211384Rounding
#print axioms A211384Rounding.origin_rows_split
#print axioms A211384Rounding.origin_rows_child
