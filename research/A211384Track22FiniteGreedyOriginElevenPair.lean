import A211384Track22FiniteGreedyOriginElevenLifted

/-!
# Two exceptional primes over seven projected divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_eleven_second {l : Finset Nat} {Y V : Nat} (hl : 1≤l.card) (hv : Y≤V) :
    (∏ r∈l, if r=7 then V else Y)≤V*Y^(l.card-1) := by
  by_cases he : 7∈l
  · rw [←Finset.mul_prod_erase _ _ he,if_pos rfl,←Finset.card_erase_of_mem he,←Finset.prod_const]
    apply Nat.mul_le_mul_left
    exact Finset.prod_le_prod' (by
      intro r hr
      rw [if_neg (Finset.mem_erase.mp hr).1])
  have hh : (∏ r∈l, if r=7 then V else Y)=Y^l.card := by
    rw [←Finset.prod_const]
    exact Finset.prod_congr rfl (by
      intro r hr
      rw [if_neg (show r≠7 by rintro rfl;contradiction)])
  rw [hh]
  exact le_trans (le_of_eq (by rw [←Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel hl]))
    (Nat.mul_le_mul_right _ hv)

theorem origin_eleven_pair {l : Finset Nat} {Y U V : Nat} (hl : l.card=7) (hu : Y≤U)
    (hv : Y≤V) :
    (∏ r∈l, if r=5 then U else if r=7 then V else Y)≤U*V*Y^5 := by
  by_cases he : 5∈l
  · rw [←Finset.mul_prod_erase _ _ he,if_pos rfl,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have hh : (l.erase 5).card=6 := by rw [Finset.card_erase_of_mem he,hl]
    have h₁ := origin_eleven_second (l:=l.erase 5) (by omega) hv
    rw [hh] at h₁
    apply le_trans _ h₁
    exact Finset.prod_le_prod' (by
      intro r hr
      rw [if_neg (Finset.mem_erase.mp hr).1])
  have h₁ := origin_eleven_second (l:=l) (by omega) hv
  rw [hl] at h₁
  have h₂ : V*Y^(7-1)≤U*V*Y^5 := by
    change V*Y^6≤_
    rw [Nat.pow_succ',←Nat.mul_assoc,Nat.mul_comm V]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)
  apply le_trans _ (le_trans h₁ h₂)
  exact Finset.prod_le_prod' (by
    intro r hr
    rw [if_neg (show r≠5 by rintro rfl;contradiction)])

theorem OriginSept.min (o : OriginSept z p r s t u v w) (hi : i∈z.primeFactors) :
    5≤ i := by
  rw [o.hset] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  have := o.hl
  have := o.hr
  have := o.hs
  have := o.ht
  have := o.hu
  have := o.hv
  have := o.hw
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_eleven_second
#print axioms A211384Rounding.origin_eleven_pair
#print axioms A211384Rounding.OriginSept.min
