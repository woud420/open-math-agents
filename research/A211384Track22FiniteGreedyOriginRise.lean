import A211384Track22FiniteGreedyOriginTri

/-!
# An earlier paid denominator forces a strict numerical quotient increase
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginRise (p q z c : Nat) :=
  ∃ i j x, Pair i j ∧ 1<x ∧ i*j*x<p*q*z ∧ i*j*x∣p*q*z ∧
    c∣lossDiv i j x ∧ Q i x<Q i (j*x) ∧
    Q i x≤lossDiv i j x*(Q i (j*x)-Q i x)

theorem origin_rise_strict (hp : 0<p) (hx : 0<x)
    (he : Q p x≤Q p (q*x)) (hc : 1<c) (hd : c∣lossDiv p q x) :
    Q p x<Q p (q*x) ∧ Q p x≤lossDiv p q x*(Q p (q*x)-Q p x) := by
  have hv : Q p x<Q p (q*x) := by
    apply lt_of_le_of_ne he
    intro hh
    have h₀ := (residual_spec (q_pos hp hx)).mpr
      (show Q p x∣1*Q p (q*x) by rw [Nat.one_mul,hh])
    exact Nat.ne_of_gt hc (Nat.eq_one_of_dvd_one (Nat.dvd_trans hd h₀))
  have hm := Nat.le_of_dvd (by omega : 0<Q p (q*x)-Q p x)
    (Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..))
  exact ⟨hv,by simpa only [lossDiv,residual_mul] using Nat.mul_le_mul_left (lossDiv p q x) hm⟩

theorem Peak.origin_earlier_payment (h : Peak p q z)
    (hp : Pair i j) (hx : 1<x) (he : i*j*x<p*q*z) (hv : i*j*x∣p*q*z)
    (hc : 1<c) (hd : c∣lossDiv i j x) : OriginRise p q z c :=
  ⟨i,j,x,hp,hx,he,hv,hd,origin_rise_strict (Nat.zero_lt_of_lt hp.left.large)
    (by omega) (h.before i j x hp hx he) hc hd⟩

end A211384Rounding
#print axioms A211384Rounding.origin_rise_strict
#print axioms A211384Rounding.Peak.origin_earlier_payment
