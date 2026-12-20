import A211384Track22FiniteTieSupplyPrime

/-!
# The product of deep multipliers supplies almost all the growth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieOutput (p x k t : Nat) :=
  tieGreedy p (tieSupply p x (tieBudget p x (k+1) (t+1)*a x))

theorem Prior.tie_supply_total (h : Prior n) (hp : IsPrime p) (hx : 1<x)
    (hs : SmallFour (p*x)) (hu : x≤u) (hv : x≤v) (hn : v<n)
    (hc : a u*a v<c*modulus (p*x)) (k t : Nat) :
    a v^t < (c*tieOutput p x k t)^(t+1) := by
  have hp' := hp.large
  have hx' : 0<x := by omega
  let D := tieBudget p x (k+1) (t+1)
  let d := D*a x
  have hd : 0<d := Nat.mul_pos (tie_reservoir_pos (by omega) hx' _ _) (positive hx')
  have hl : ∀ i∈tieSupply p x d, 0< i := fun _ hi=>(tie_supply_iff.mp hi).1
  have hm := Nat.le_of_dvd (Nat.mul_pos (tie_greedy_pos (by omega : 0<p) hl) hd)
    (tie_supply_dvd hp hx' (Nat.dvd_mul_left ..))
  have hg : a v < c*tieOutput p x k t*D := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a x)
    rw [Nat.mul_comm (a v)]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (term_mono hu))
      (Nat.lt_of_lt_of_le hc (Nat.le_trans (Nat.mul_le_mul_left _ hm)
        (Nat.le_of_eq (by unfold tieOutput d D;ac_rfl))))
  have ht := Nat.pow_lt_pow_left hg (by omega : t+1≠0)
  rw [Nat.pow_succ (a v), Nat.mul_pow] at ht
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le ht
    (Nat.mul_le_mul_left _ (h.tie_budget_price hp hx hs hv hn _ _)))

theorem Prior.tie_supply_exact (h : Prior n) (hp : TieLeast p (p*x)) (hx : 1<x)
    (hs : SmallFour (p*x)) (hu : x≤u) (hv : x≤v) (hn : v<n)
    (hc : a u*a v<c*modulus (p*x)) (hw : x≤w^(k+1)) (hb : 0<b)
    (hg : (tieOffset p (k+1) 2)^((k+2)*(k+1))<x)
    (ha : (c*b^w)^2≤a v) :
    ∃ i, TieStrong p x b k i := by
  have hp' := hp.1.large
  have hx' : 0<x := by omega
  let D := tieBudget p x (k+1) 2
  have hd : 0<(D*a x) := Nat.mul_pos (tie_reservoir_pos (by omega) hx' _ _) (positive hx')
  have h₅ := tie_supply_root ha (h.tie_budget_price hp.1 hx hs hv hn (k+1) 2)
  have hh : b^w*(D*a x)<modulus (p*x) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=c)
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (by unfold D;ac_rfl))
      (Nat.mul_le_mul (term_mono hu) h₅)) hc
  obtain ⟨i,_,he⟩ := tie_supply_heavy hp hx hw hg (Nat.dvd_refl _) hd hb hh
  exact ⟨i,he⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_supply_total
#print axioms A211384Rounding.Prior.tie_supply_exact
