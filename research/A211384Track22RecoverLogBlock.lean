import A211384Track22RecoverLogClear

/-!
# Height and degree of a polynomial supported on consecutive roots
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Polynomial Finset

noncomputable def logPair (v : ℕ) : ℤ[X] :=
  (X-Polynomial.C (v:ℤ))*(X-Polynomial.C ((v+1:ℕ):ℤ))

noncomputable def logBlock (b : ℕ) (e : ℕ → ℕ) (m : ℕ) : ℤ[X] :=
  ∏ i ∈ range m, logPair (b+i)^e i

variable {e : ℕ → ℕ} {m : ℕ}

theorem logBlock_degree (he : ∀ i, e i ≤ 2*n) (b m : ℕ) :
    (logBlock b e m).natDegree ≤ 4*m*n := by
  have hh (i : ℕ) (_ : i ∈ range m) :
      ((logPair (b+i))^e i).natDegree ≤ 4*n := by
    rw [natDegree_pow]
    have hu : (logPair (b+i)).natDegree ≤ 2 :=
      natDegree_mul_le.trans (by rw [natDegree_X_sub_C,natDegree_X_sub_C])
    exact (Nat.mul_le_mul (he i) hu).trans_eq (by ring)
  refine (natDegree_prod_le _ _).trans ((sum_le_sum hh).trans ?_)
  rw [sum_const,smul_eq_mul,card_range]
  exact le_of_eq (by ring)

theorem logBlock_clear (he : n ≤ e i) (hi : i < m) (hv : v=b+i ∨ v=b+i+1) :
    clears (logBlock b e m) n v := by
  have hq : clears (logPair (b+i)^n) n v := by
    rw [logPair,mul_pow]
    rcases hv with rfl|rfl
    · exact clears.mul (clear_factor _ _) _
    rw [mul_comm];exact clears.mul (clear_factor _ _) _
  have hd : logPair (b+i)^n ∣ logBlock b e m :=
    (pow_dvd_pow _ he).trans (dvd_prod_of_mem _ (mem_range.mpr hi))
  obtain ⟨R,hr⟩ := hd
  rw [hr]
  exact hq.mul _

theorem logBlock_grow {P : ℤ[X]} (hv : v+1 ≤ d)
    (hp : ∀ j, (P.coeff j).natAbs ≤ t) (i : ℕ) :
    ((P*(X-Polynomial.C (v:ℤ))).coeff i).natAbs ≤ t*d := by
  rw [mul_sub,coeff_sub,coeff_mul_C]
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  have hh : ((P*X).coeff i).natAbs ≤ t := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_mul_X];exact hp _
  refine (Nat.add_le_add hh (Nat.mul_le_mul_right _ (hp i))).trans ?_
  rw [Nat.add_comm,←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hv

theorem logPair_grow {P : ℤ[X]} (hv : v+2 ≤ d)
    (hp : ∀ j, (P.coeff j).natAbs ≤ t) (m i : ℕ) :
    ((P*logPair v^m).coeff i).natAbs ≤ t*d^(2*m) := by
  induction m generalizing i with
  | zero => simpa using hp i
  | succ m ih =>
    rw [pow_succ,←mul_assoc,logPair,←mul_assoc,Nat.mul_succ,Nat.pow_add,
      sq d,←Nat.mul_assoc,←Nat.mul_assoc]
    exact logBlock_grow hv (logBlock_grow (by omega : v+1 ≤ d) (by exact ih)) _

theorem logBlock_height (he : ∀ i, e i ≤ 2*n) (hb : b+m+1 ≤ d) (i : ℕ) :
    ((logBlock b e m).coeff i).natAbs ≤ d^(4*m*n) := by
  induction m generalizing i with
  | zero =>
    simp [logBlock,coeff_one]
    split <;> simp
  | succ m ih =>
    rw [logBlock,prod_range_succ]
    have hh := logPair_grow (by omega : b+m+2 ≤ d) (ih (by omega)) (e m) i
    rw [←Nat.pow_add] at hh
    apply hh.trans
    apply Nat.pow_le_pow_right (by omega)
    have := he m
    nlinarith

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.logBlock_degree
#print axioms A211384Rounding.LastFall.logBlock_clear
#print axioms A211384Rounding.LastFall.logBlock_grow
#print axioms A211384Rounding.LastFall.logPair_grow
#print axioms A211384Rounding.LastFall.logBlock_height
