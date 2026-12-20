import A211384Track22FiniteTieCubeTotal

/-!
# The reduced increments supply at least 117 over 125 of the required binary length
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_gain_output (h : Prior n) (hp : IsPrime p) (hx : 1<x)
    (hs : SmallFour (p*x)) (hu : a x≤a u) (hv : x≤v) (hn : v<n)
    (hc : a u*a v<modulus (p*x)) (k : Nat) :
    a v^117 < tieGain p (tieBudget p x k 16*a x)
      (tieSupply p x (tieBudget p x k 16*a x))^125 := by
  let D := tieBudget p x k 16
  let d := D*a x
  let G := tieGain p d (tieSupply p x d)
  have hp' := hp.large
  have hx' : 0<x := by omega
  have hD : 0<D := tie_reservoir_pos (by omega) hx' _ _
  have hd : 0<d := Nat.mul_pos hD (positive hx')
  have hm := tie_gain_supply hp hx' hd (Nat.dvd_mul_left ..)
  have hg : a v < G*D := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a x)
    rw [Nat.mul_comm (a v),Nat.mul_assoc G]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hu) (Nat.lt_of_lt_of_le hc hm)
  have ht : D^125≤a v^8 := by
    apply Nat.le_trans (Nat.pow_le_pow_right hD (by decide : 125≤16*8))
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (h.tie_budget_price hp hx hs hv hn k 16) _
  have hh := Nat.pow_lt_pow_left hg (by decide : 125≠0)
  rw [Nat.mul_pow,show a v^125=a v^117*a v^8 by rw [←Nat.pow_add]] at hh
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_left _ ht))

theorem tie_gain_odd (hp : TieLeast p (p*x)) (hi : i∈tieSupply p x d) (ha : a x∣d) :
    3≤x/i ∧ ¬2∣x/i ∧ (3∣x/i → p=2) := by
  obtain ⟨hi,hv,ht,he⟩ := tie_supply_iff.mp hi
  have h₁ : ¬p∣x/i := by
    intro h
    have hh := Nat.mul_dvd_mul_right h i
    rw [Nat.div_mul_cancel ht] at hh
    exact he (Nat.dvd_trans (divides hh) ha)
  have hp' := hp.1.large
  have h₂ : ¬2∣x/i := by
    intro hh
    have h₃ := hp.2 2 ⟨twoPrime,Nat.dvd_mul_left_of_dvd
      (Nat.dvd_trans hh (Nat.div_dvd_of_dvd ht)) _⟩
    exact h₁ (by rwa [show p=2 by omega])
  have h₃ : 1<x/i := by
    by_contra! hh
    have := Nat.mul_le_mul_right i hh
    rw [Nat.div_mul_cancel ht] at this
    omega
  refine ⟨by omega,h₂,?_⟩
  intro hh
  have h₄ := hp.2 3 ⟨threePrime,Nat.dvd_mul_left_of_dvd
    (Nat.dvd_trans hh (Nat.div_dvd_of_dvd ht)) _⟩
  have h₅ : p≠3 := fun h=>h₁ (by rwa [h])
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_gain_output
#print axioms A211384Rounding.tie_gain_odd
