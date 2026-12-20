import A211384Track22FiniteTieTotient

/-!
# Totient density among all proper sources
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieTotientSpike (p x v t k i : Nat) :=
  i∈tieSupply p x (tieBudget p x (k+1) (t+1)*a x) ∧
    a v^(t*i.totient) <
      tieIncrement p (tieBudget p x (k+1) (t+1)*a x) i^((t+1)*(x-x.totient))

theorem tie_totient_strict (hx : 1<x) : x.totient<x := by
  have hp := Nat.totient_pos.mpr (by omega : 0<x)
  have hl : ∀ i∈[1], i<x ∧ i∣x := by
    intro i hi
    rw [List.mem_singleton.mp hi]
    exact ⟨hx,Nat.one_dvd x⟩
  have ht := tie_totient_sum (by omega : 0<x) hl (by simp)
  rw [List.map_singleton,List.sum_singleton,Nat.totient_one] at ht
  omega

theorem tie_totient_spend (hx : 1<x) (hp : 0<p) (hv : 0<v)
    (hh : ∀ i∈tieSupply p x d, tieIncrement p d i^((t+1)*(x-x.totient))≤
      a v^(t*i.totient)) :
    tieGain p d (tieSupply p x d)^(t+1)≤a v^t := by
  have h₁ := tie_totient_strict hx
  have h₂ := positive hv
  have h₃ := Nat.pow_pos h₂ (n:=t)
  let G := tieGain p d (tieSupply p x d)
  have hm := tie_totient_gain (by omega : 0<x) hp
    (Nat.mul_pos (by omega : 0<t+1) (by omega : 0<x-x.totient)) h₃ (d:=d)
    (by intro i hi;rw [←Nat.pow_mul];exact hh _ hi)
  have ht : (G^(t+1))^(x-x.totient)≤(a v^t)^(x-x.totient) := by
    rw [←Nat.pow_mul]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos h₃ (n:=x.totient))
    rwa [←Nat.pow_add,Nat.sub_add_cancel h₁.le]
  exact Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge ht (Nat.pow_lt_pow_left hg (by omega)))

end A211384Rounding
#print axioms A211384Rounding.tie_totient_strict
#print axioms A211384Rounding.tie_totient_spend
