import A211384Track22FiniteGreedyOriginSandwich

/-!
# Comparing the two columns in the repeated-prime case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originLow (b p j : Nat) := originPure b (p*j)
def originHigh (b p j : Nat) := originPure b (p*(p*j))
def originLevel (p z b : Nat) := b^((p*p*z).log2+1)
def originToll (p z b : Nat) := originLevel p z b ^ 2

theorem origin_double_rows (hp : IsPrime p) (hi : 0< i) :
    originRows p (p*i) = (originRows p i).image (fun j=>p*j) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hx := Nat.mul_pos hp' hi
  ext j
  rw [origin_rows_iff hx,Finset.mem_image]
  constructor
  · rintro ⟨hd,hn⟩
    obtain ⟨u,hu,he⟩ := origin_rows_split hp hi
      (by rw [Nat.mul_assoc];exact Nat.mul_dvd_mul_left _ hd : p*j∣p*p*i)
      (by rw [Nat.mul_comm];exact fun h=>hn ((Nat.dvd_div_iff_mul_dvd hd).mpr h))
    rw [Nat.mul_assoc] at he
    exact ⟨u,hu,(Nat.mul_left_cancel hp' he).symm⟩
  rintro ⟨u,hu,rfl⟩
  obtain ⟨hd,hn⟩ := (origin_rows_iff hi).mp hu
  rw [Nat.mul_div_mul_left _ _ hp']
  exact ⟨Nat.mul_dvd_mul_left _ hd,hn⟩

theorem origin_parallel_product (hp : IsPrime p) (hi : 0< i) (b : Nat) :
    originColumn b p (p*i) = ∏ j∈originRows p i,originHigh b p j := by
  rw [originColumn,origin_double_rows hp hi,Finset.prod_image]
  · rfl
  exact fun _ _ _ _ he=>Nat.mul_left_cancel (Nat.zero_lt_of_lt hp.large) he

theorem origin_parallel_stem (hp : IsPrime p) (hi : 0< i) (b : Nat) :
    originStem b p (p*i) = ∏ j∈(originRows p i).erase i,originHigh b p j := by
  have hv := Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi
  apply Nat.eq_of_mul_eq_mul_left (origin_pure_pos (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hv) b)
  have h₁ : originPure b (p*(p*i))*originStem b p (p*i)=originColumn b p (p*i) :=
    Finset.mul_prod_erase _ (fun j=>originPure b (p*j)) (origin_rows_self hp.large hv)
  rw [h₁,origin_parallel_product hp hi]
  exact (Finset.mul_prod_erase _ (originHigh b p) (origin_rows_self hp.large hi)).symm

theorem origin_level_mono (hb : 0<b) (h : i≤p*p*z) :
    b^(i.log2+1)≤originLevel p z b :=
  Nat.pow_le_pow_right hb (Nat.add_le_add_right (by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two];exact Nat.log_mono_right h) _)

end A211384Rounding
#print axioms A211384Rounding.origin_parallel_stem
#print axioms A211384Rounding.origin_parallel_product
