import A211384Track22FiniteGreedyOriginWideBundleCost

/-!
# The four-row multiplier product outside the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K S : Finset Nat}

def originBundleSheet (K : Finset Nat) (n x : Nat) :=
  (n.properDivisors \ x.divisors).filter (fun d=>(K.filter (fun r=>d∣n/r)).card≤4)

theorem origin_bundle_bound (hn : 0<n) (hd : x∣n) (K : Finset Nat) :
    (∏ d∈originBundleSheet K n x,multiplier d)≤
      originDebt n/originDebt x*residual (a n) (a x) := by
  rw [origin_debt_jump hn hd]
  apply Nat.le_of_dvd
  · exact Finset.prod_pos fun _ h=>mul_pos_of_step (Nat.pos_of_dvd_of_pos
      (Nat.mem_divisors.mp (Finset.mem_sdiff.mp h).1).1 hn)
  apply Finset.prod_dvd_prod_of_subset
  intro d hv
  obtain ⟨hh,hu⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1
  exact Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr
    ⟨(Nat.mem_properDivisors.mp hh).1,hn.ne'⟩,hu⟩

theorem origin_bundle_column (hn : 0<n) (x : Nat) (K : Finset Nat) :
    (∏ r∈K,∏ d∈(originBundleSheet K n x).filter (fun d=>d∣n/r),multiplier d)≤
      (∏ d∈originBundleSheet K n x,multiplier d)^4 := by
  simp only [Finset.prod_filter (s:=originBundleSheet K n x)]
  rw [Finset.prod_comm,←Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro d hd
  rw [←Finset.prod_filter (fun r=>d∣n/r) (fun _=>multiplier d),Finset.prod_const]
  have h₁ := (Nat.mem_properDivisors.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).1).1
  exact Nat.pow_le_pow_right (mul_pos_of_step (Nat.pos_of_dvd_of_pos h₁ hn))
    (Finset.mem_filter.mp hd).2

theorem OriginBundles.sheet (o : OriginBundles p z k K) (hn : 0<p*p*z)
    (hr : r∈K) (x : Nat) :
    a (p*p*z/r)∣originBundleCost K (p*p*z) r*a (Nat.gcd (p*p*z/r) x)*
      (∏ d∈(originBundleSheet K (p*p*z) x).filter (fun d=>d∣p*p*z/r),multiplier d) := by
  obtain ⟨hv,_,hd,_⟩ := o.admissible _ hr
  have h₁ := Nat.dvd_mul_left_of_dvd hd (p*p)
  have h₂ := Nat.div_pos (Nat.le_of_dvd hn h₁) (show 0<r by omega)
  apply origin_outer_cover h₂
  intro d _ hd'
  by_cases hx : d∣x
  · exact .inr (Nat.dvd_mul_left_of_dvd (divides (Nat.dvd_gcd hd' hx)) _)
  by_cases hc : 4<(K.filter (fun s=>d∣p*p*z/s)).card
  · exact .inr (Nat.dvd_mul_right_of_dvd (o.cost_dvd hr hd' hc) _)
  left
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Nat.mem_properDivisors.mpr
    ⟨Nat.dvd_trans hd' (Nat.div_dvd_of_dvd h₁),lt_of_le_of_lt
      (Nat.le_of_dvd h₂ hd') (Nat.div_lt_self hn hv)⟩,
      fun h=>hx (Nat.mem_divisors.mp h).1⟩,Nat.le_of_not_lt hc⟩

end A211384Rounding
#print axioms A211384Rounding.origin_bundle_bound
#print axioms A211384Rounding.origin_bundle_column
#print axioms A211384Rounding.OriginBundles.sheet
