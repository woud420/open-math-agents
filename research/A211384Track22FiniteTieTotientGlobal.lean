import A211384Track22FiniteTieTotientBound

/-!
# A uniform reciprocal cofactor estimate with a double logarithm loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_totient_global (h : Peak p q (r*x)) (hz : 27≤r*x) (hc : ¬Nat.Prime (r*x))
    (hr : TieLeast r (r*x)) (hx : 1<x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (ht : (tieOffset r (k+1) 2)^((k+2)*(k+1))<x)
    (hl : ∀ i, 0< i → i<x → i∣x → x^k< i^(k+1) → (x/i)^(k+1)<x →
      Nat.gcd (multiplier (r*i)) (K r x)^(2*(tieRho x-1)*(x/i)) ≤ a (r*x-1)) :
    FailedComposite p q (r*x) ∧ Earlier (p*q*(r*x)) := by
  apply h.tie_totient_linear (t:=1) (b:=2*(tieRho x-1)) hz hc hr hx hs hh ht
    (by decide : 0<1)
  · rw [one_mul,mul_one,mul_assoc,Nat.sub_mul,one_mul]
    exact Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right (tie_totient_ratio (by omega : 0<x)) _)
  · simpa using hl

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_totient_global
