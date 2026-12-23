import A211384Track22ActualRecoverLimit

/-!
# The maximum affordable rounded quotient at each step
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- Number of whole levels allowed by the interior growth, before rounding. -/
def allowance (n p i : ℕ) : ℕ :=
  (interiorGain p i - Q p (i-1)*fee n i)/a i

def upperMark (n p i : ℕ) : ℕ :=
  Q p (i-1) + allowance n p i + K p i -
    (if interiorGain p i < Q p (i-1)*fee n i then 1 else 0)

theorem upperMark_bound (hp : 1 < p) (hi : 3 ≤ i) (he : ¬ Earlier n) :
    Q p i ≤ upperMark n p i := by
  unfold upperMark
  split
  · rename_i hg
    have hh := rise_strict hp hi he (d:=0) (by simpa using hg)
    omega
  have hx := positive (show 0 < i by omega)
  have hu : interiorGain p i - Q p (i-1)*fee n i < (allowance n p i+1)*a i :=
    (Nat.div_lt_iff_lt_mul hx).mp (Nat.lt_succ_self _)
  have hh := rise_strict hp hi he (d:=allowance n p i+1) (by omega)
  omega

def riseCap (n p i : ℕ) : ℕ :=
  upperMark n p i/K p i*K p i - Q p (i-1)

theorem riseCap_bound (hp : 1 < p) (hi : 3 ≤ i) (he : ¬ Earlier n) :
    Q p i ≤ Q p (i-1) + riseCap n p i := by
  have hv := Nat.mul_le_mul_right (K p i)
    (Nat.div_le_div_right (c:=K p i) (upperMark_bound hp hi he))
  rw [Nat.div_mul_cancel (pitch_dvd hp hi)] at hv
  unfold riseCap
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.upperMark_bound
#print axioms A211384Rounding.LastFall.riseCap_bound
