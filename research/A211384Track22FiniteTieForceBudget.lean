import A211384Track22FiniteTieForceShadow

/-!
# All sources below any prescribed sublinear power cost an arbitrarily small power of the endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieOffset (p k t : Nat) :=
  let w := tieThreshold p (2*(k+1)*t)
  w.factorial^w

theorem tie_budget_all (hp : 0<p) (hx : 1<x) (hi : i∣x)
    (hl : (tieOffset p k t*i)^(k+1)<x^k) :
    a (p*i)∣tieBudget p x k t*a x := by
  have hx' : 0<x := by omega
  have hh := Nat.pos_of_dvd_of_pos hi hx'
  apply (residual_spec (positive (Nat.mul_pos hp hh))).mp
  exact tie_weighted_root (tie_at_pos hp hh) (Nat.pow_pos (tie_shadow_pos hp hx' _))
    (tie_total_pos hx) (tie_shadow_cover hp hi hx' hl)

theorem Prior.tie_budget_price (h : Prior n) (hp : IsPrime p)
    (hx : 1<x) (hs : SmallFour (p*x)) (hv : x≤v) (hn : v<n) (k t : Nat) :
    tieBudget p x k t^t≤a v := by
  have hp' := hp.large
  have ht := tie_total_pos hx
  have hh := h.tie_shadow_price hp (by omega) hs hv hn (2*(k+1)*t)
  rw [Nat.pow_mul] at hh
  have h₁ := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pow_pos
    (tie_shadow_pos (by omega : 0<p) (by omega : 0<x)
      (tieThreshold p (2*(k+1)*t))) (n:=2*(k+1)))
    (tie_root_charge (Nat.pow_pos (tie_shadow_pos (by omega : 0<p)
      (by omega : 0<x) _)) (tieTotal x)).2) t
  have h₂ := Nat.le_trans h₁ hh
  rw [←Nat.pow_mul,Nat.mul_comm (tieTotal x),Nat.pow_mul] at h₂
  exact Nat.le_of_not_lt (fun he=>Nat.not_lt_of_ge h₂ (Nat.pow_lt_pow_left he ht.ne'))

theorem tie_budget_miss (hp : 0<p) (hx : 1<x) (hi : i∣x)
    (hl : ¬a (p*i)∣y*(tieBudget p x k t*a x)) :
    x^k≤(tieOffset p k t*i)^(k+1) :=
  Nat.le_of_not_lt (fun he=>hl (Nat.dvd_trans (tie_budget_all hp hx hi he) (Nat.dvd_mul_left ..)))

end A211384Rounding
#print axioms A211384Rounding.tie_budget_all
#print axioms A211384Rounding.Prior.tie_budget_price
#print axioms A211384Rounding.tie_budget_miss
