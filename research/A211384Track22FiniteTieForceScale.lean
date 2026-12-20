import A211384Track22FiniteTieForceBudget

/-!
# The budget fits even at a much smaller endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_shade_scale (h : Prior n) (hp : IsPrime p)
    (hx : 0<x) (hs : SmallFour (p*x)) (hv : x≤(2*p+1)^j*v)
    (hn : v<n) (hr : r∈x.primeFactors) :
    tieShade p x (tieThreshold p (j+t)) r^t≤a v := by
  have hp' := hp.large
  rw [tieShade]
  split
  · rename_i hd
    have hi := tie_chunk_not_all hp hs hr _ hd
    apply Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0<x/tieChunk (tieThreshold p (j+t)) r)))
    apply h.tie_repeat_fee hp' hi _ hn
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0<2*p+1) (n:=j))
    rw [←Nat.mul_assoc,←Nat.pow_add]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (tie_chunk_price p (j+t) hr))
    rw [Nat.mul_div_cancel' hd]
    exact hv
  rw [Nat.one_pow]
  have hh := Nat.pos_of_mul_pos_left (by omega : 0<(2*p+1)^j*v)
  exact positive hh

theorem Prior.tie_shadow_scale (h : Prior n) (hp : IsPrime p)
    (hx : 0<x) (hs : SmallFour (p*x)) (hv : x≤(2*p+1)^j*v) (hn : v<n) (t : Nat) :
    tieShadow p x (tieThreshold p (j+t))^t≤a v^tieTotal x := by
  rw [tieShadow,tieTotal,←Finset.prod_pow_eq_pow_sum,←Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro r hr
  rw [←Nat.pow_mul,Nat.mul_comm _ t,Nat.pow_mul]
  exact Nat.pow_le_pow_left (h.tie_shade_scale hp hx hs hv hn hr) _

theorem Prior.tie_budget_scale (h : Prior n) (hp : IsPrime p)
    (hx : 1<x) (hs : SmallFour (p*x)) (hv : x≤(2*p+1)^8*v) (hn : v<n) (k : Nat) :
    tieBudget p x k 8^4≤a v := by
  have hp' := hp.large
  have ht := tie_total_pos hx
  have hh := h.tie_shadow_scale hp (by omega) hs
    (Nat.le_trans hv (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (by omega : 8≤2*(k+1)*4)))) hn (2*(k+1)*4)
  rw [show 2*(k+1)*4+2*(k+1)*4=2*(k+1)*8 by omega,Nat.pow_mul] at hh
  have h₁ := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pow_pos
    (tie_shadow_pos (by omega : 0<p) (by omega : 0<x)
      (tieThreshold p (2*(k+1)*8))) (n:=2*(k+1)))
    (tie_root_charge (Nat.pow_pos (tie_shadow_pos (by omega : 0<p)
      (by omega : 0<x) _)) (tieTotal x)).2) 4
  have h₂ := Nat.le_trans h₁ hh
  rw [←Nat.pow_mul,Nat.mul_comm (tieTotal x),Nat.pow_mul] at h₂
  exact Nat.le_of_not_lt (fun he=>Nat.not_lt_of_ge h₂ (Nat.pow_lt_pow_left he ht.ne'))

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_shade_scale
#print axioms A211384Rounding.Prior.tie_shadow_scale
#print axioms A211384Rounding.Prior.tie_budget_scale
