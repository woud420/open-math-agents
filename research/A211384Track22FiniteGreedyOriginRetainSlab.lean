import A211384Track22FiniteGreedyOriginRetainDeep

/-!
# Paying for the upper modulus by local rows and a single tail
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originUpperProduct (p : Nat) (l : Finset Nat) := ∏ j∈l,multiplier (p*p*j)

theorem origin_clipped_cover (hp : IsPrime p) (hx : 0< i) (hj : j∈originRows p i)
    (hb : a (p*i)∣b)
    (hh : ∀ u∈originRows p i,u∉l → a (p*p*u)∣b) :
    a (p*p*j)∣originUpperProduct p (originRows p j ∩ l)*b := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have h₀ := Nat.mul_pos hp' hp'
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases he : j∈l
    · have hj' := origin_rows_pos hj
      have hv := Nat.mul_pos h₀ hj'
      have h₁ := Finset.mem_inter.mpr ⟨origin_rows_self hp.large hj',he⟩
      obtain ⟨hd,hn⟩ := (origin_rows_iff hx).mp hj
      unfold originUpperProduct
      rw [←multiplier_eq hv,←Finset.mul_prod_erase _ _ h₁,Nat.mul_assoc (multiplier ..)]
      apply Nat.mul_dvd_mul_left
      apply (part_spec (p*p*j) (p*p*j) _).mpr
      intro u hu hl hd'
      by_cases hh : u∣p*j
      · exact Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (divides
          (Nat.dvd_trans hh (Nat.mul_dvd_mul_left p hd))) hb) _
      obtain ⟨k,hk,rfl⟩ := origin_rows_split hp hj' hd' hh
      obtain ⟨hk',hk''⟩ := (origin_rows_iff hj').mp hk
      have ht := Nat.lt_of_mul_lt_mul_left hl
      have hs : originRows p k ∩ l ⊆ (originRows p j ∩ l).erase j := by
        intro d h
        obtain ⟨h,h'⟩ := Finset.mem_inter.mp h
        have hw := Nat.le_of_dvd (origin_rows_pos hk)
          ((origin_rows_iff (origin_rows_pos hk)).mp h).1
        exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_inter.mpr
          ⟨origin_rows_child hj' hk' hk'' hp h,h'⟩⟩
      exact Nat.dvd_trans (ih k ht (origin_rows_child hx hd hn hp hk)) (Nat.mul_dvd_mul_right
        (Finset.prod_dvd_prod_of_subset _ _ _ hs) _)
    exact Nat.dvd_mul_left_of_dvd (hh j hj he) _

def originLocal (p i k : Nat) := insert i (originRows p i ∩ originLayer i k)

theorem origin_local_sub (hp : 1<p) (hi : 0< i) (k : Nat) :
    originLocal p i k⊆originRows p i :=
  Finset.insert_subset (origin_rows_self hp hi) Finset.inter_subset_left

theorem origin_local_upper (hp : IsPrime p) (hi : 0< i) (k : Nat) :
    Q p (p*i)∣originUpperProduct p (originLocal p i k)*originSidePurse p i k := by
  apply Nat.dvd_of_mul_dvd_mul_right (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi))
  rw [quot,←Nat.mul_assoc p p,Nat.mul_assoc (originUpperProduct ..)]
  have hh : ∀ u∈originRows p i,u∉originLocal p i k →
      a (p*p*u)∣originSidePurse p i k*a (p*i) := by
    intro u hu hv
    have hd := ((origin_rows_iff hi).mp hu).1
    have ht : u≠i := fun h=>hv (by rw [h];exact Finset.mem_insert_self _ _)
    have he : u∉originLayer i k := fun h=>hv (Finset.mem_insert_of_mem
      (Finset.mem_inter.mpr ⟨hu,h⟩))
    exact origin_side_purse_covers hi
      ⟨origin_rows_pos hu,Nat.lt_of_le_of_ne (Nat.le_of_dvd hi hd) ht,hd⟩ he p
  have hd := origin_clipped_cover hp hi (origin_rows_self hp.large hi) (Nat.dvd_mul_left ..) hh
  rwa [Finset.inter_eq_right.mpr (origin_local_sub hp.large hi k)] at hd

end A211384Rounding
#print axioms A211384Rounding.origin_local_upper
