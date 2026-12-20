import A211384Track22FiniteTieFifthOdd

/-!
# Comparing all reduced increments with the large jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_fifth_bound (hx : 0<x) (hl : ∀ i∈l, 0< i ∧ i∣x)
    (ho : l.Pairwise (· > ·)) (p d : Nat)
    (hm : ∀ i∈l, 3≤x/i ∧ ¬2∣x/i)
    (he : ∀ i∈l, ((tieIncrement p d i).log2+1)^5*(x/i)^7≤y^5) :
    tieGain p d l^200≤(2^y)^191 := by
  obtain ⟨l',ho',hl',ht⟩ := tie_gain_exponent hx hl ho p d
  have hh := tie_fifth_odd (l:=l') (f:=fun r=>(tieIncrement p d (x/r)).log2+1) (y:=y) (by
    intro r hr
    obtain ⟨i,hi,_,he',hh⟩ := hl' r hr
    rw [hh,he']
    exact he i hi) ho' (by
      intro r hr
      obtain ⟨i,hi,_,he',_⟩ := hl' r hr
      rw [he']
      exact hm i hi)
  apply Nat.le_trans (Nat.pow_le_pow_left ht _)
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm y,Nat.mul_comm _ 200]
  exact Nat.pow_le_pow_right (by decide) (by omega)


theorem Prior.tie_fifth_output (h : Prior n) (hp : IsPrime p) (hx : 1<x)
    (hs : SmallFour (p*x)) (hu : a x≤a u) (hv : x≤v) (hn : v<n)
    (hc : a u*a v<modulus (p*x)) (k : Nat) :
    a v^191 < tieGain p (tieBudget p x k 25*a x)
      (tieSupply p x (tieBudget p x k 25*a x))^200 := by
  let D := tieBudget p x k 25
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
  have ht : D^200≤a v^9 := by
    apply Nat.le_trans (Nat.pow_le_pow_right hD (by decide : 200≤25*9))
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (h.tie_budget_price hp hx hs hv hn k 25) _
  have hh := Nat.pow_lt_pow_left hg (by decide : 200≠0)
  rw [Nat.mul_pow,show a v^200=a v^191*a v^9 by rw [←Nat.pow_add]] at hh
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_left _ ht))

end A211384Rounding
#print axioms A211384Rounding.tie_fifth_bound
#print axioms A211384Rounding.Prior.tie_fifth_output
