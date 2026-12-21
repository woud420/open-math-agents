import A211384Track22FiniteReturnOctaveCount

/-!
# Summing the cumulative pair counts over all dyadic thresholds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_octave_sum {S : Finset Nat}
    (hp : ∀ r∈S, Nat.Prime r ∧ ¬2∣r ∧ r∣z)
    (ho : ∀ k<u, ¬ReturnOctave z (2^(k+1)) b) :
    S.card*S.card*u ≤ (∑ x∈S ×ˢ S, min (Nat.log 2 (x.1*x.2)) u) +
      S.card*u + u*(u+1)*b := by
  induction u with
  | zero => simp
  | succ u ih =>
    let P := S ×ˢ S
    let f := fun x : Nat × Nat => Nat.log 2 (x.1*x.2)
    have hi := ih (fun k hk=>ho k (by omega))
    have hh := return_octave_below hp ho
    have hm : (∑ x∈P, min (f x) u) + P.card =
        (∑ x∈P, min (f x) (u+1)) + (P.filter (fun x=>f x<u+1)).card := by
      have he (x : Nat × Nat) (_ : x∈P) :
          min (f x) u + 1=min (f x) (u+1)+(if f x<u+1 then 1 else 0) := by split <;> omega
      simpa only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one,
        Finset.sum_boole,Nat.cast_id] using Finset.sum_congr (rfl : P=P) he
    rw [show P.card=S.card*S.card from Finset.card_product S S] at hm
    change (P.filter (fun x=>f x<u+1)).card≤S.card+(u+1)*(2*b) at hh
    dsimp only [P,f] at hm hh
    linarith only [hi,hh,hm]

theorem return_octave_sum_upper {S : Finset Nat}
    (hp : ∀ r∈S, Nat.Prime r ∧ ¬2∣r ∧ r∣z)
    (hz : z≠0) :
    (∑ x∈S ×ˢ S, min (Nat.log 2 (x.1*x.2)) u) ≤ (Nat.log 2 z+1)*(2*S.card) := by
  let P := S ×ˢ S
  let f := fun x : Nat × Nat => min (Nat.log 2 (x.1*x.2)) u
  have hi : 2^(∑ x∈P, f x) ≤ ∏ x∈P, x.1*x.2 := by
    rw [←Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro x hx
    obtain ⟨hr,hs⟩ := Finset.mem_product.mp hx
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (min_le_left ..))
      (Nat.pow_log_le_self _ (Nat.mul_ne_zero (hp _ hr).1.ne_zero (hp _ hs).1.ne_zero))
  have he : (∏ x∈P, x.1*x.2)=(∏ r∈S, r)^(2*S.card) := by
    rw [Finset.prod_product]
    have ht (x : Nat) : (∏ y∈S, x*y)=x^S.card*(∏ y∈S, y) := by
      rw [Finset.prod_mul_distrib,Finset.prod_const]
    simp_rw [ht]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow]
    rw [two_mul,Nat.pow_add]
  have hd : (∏ r∈S, r)∣z := by
    apply Nat.dvd_trans (Finset.prod_dvd_prod_of_subset S z.primeFactors id ?_)
      (Nat.prod_primeFactors_dvd _)
    exact fun r hr=>Nat.mem_primeFactors.mpr ⟨(hp _ hr).1,(hp _ hr).2.2,hz⟩
  rw [he] at hi
  have hb := Nat.le_trans hi (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hd) _)
  have ha := Nat.le_trans hb (Nat.pow_le_pow_left
    (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) z)) _)
  rw [←Nat.pow_mul] at ha
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ha

end A211384Rounding
#print axioms A211384Rounding.return_octave_sum
#print axioms A211384Rounding.return_octave_sum_upper
