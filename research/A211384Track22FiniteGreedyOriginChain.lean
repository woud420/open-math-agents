import A211384Track22OriginCornerStrip
import A211384Track22FiniteTieSliceChain
import A211384Track22FiniteFourthJoint
import A211384Track22FiniteCornerLinked
import A211384Track22FiniteTieFundSlots

/-!
# Paying for each earlier term only where its multiplier survives
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originPiece (p d i : Nat) :=
  Nat.gcd (residual (a (p*i)) d) (multiplier (p*i))

theorem origin_chain_pay (hp : IsPrime p) (hx : 0<x) (hn : x<2^n) (hd : a x∣d)
    (hh : ∀ i, 0< i → i∣x → originPiece p d i∣b) :
    a (p*x)∣b^n*d := by
  induction n generalizing x with
  | zero => rw [Nat.pow_zero] at hn;omega
  | succ n ih =>
    have hv := Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hx
    rw [←multiplier_eq hv,Nat.pow_succ']
    apply corner_strip_discount (mul_pos_of_step hv) (modulus_pos _)
    · refine tie_fund_mod hp hx (Nat.dvd_trans hd (Nat.dvd_mul_left ..)) ?_
      intro j hj hl hu
      obtain ⟨r,y,hr,hy,he⟩ := prime_deletion hl hu
      have h₁ := Nat.mul_le_mul_right y hr.large
      have h₂ := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0<r*y)) he
      rw [Nat.pow_succ'] at hn
      exact ih hj (by omega) (Nat.dvd_trans (divides hu) hd)
        (fun i hi he=>hh i hi (Nat.dvd_trans he hu))
    rw [multiplier_eq hv]
    exact hh x hx (Nat.dvd_refl _)

theorem origin_chain_mod (hp : IsPrime p) (hx : 0<x) (hn : x≤2^n) (hd : a x∣d)
    (hh : ∀ i, 0< i → i<x → i∣x → originPiece p d i∣b) :
    modulus (p*x)∣b^n*d := by
  refine tie_fund_mod hp hx (Nat.dvd_trans hd (Nat.dvd_mul_left ..)) ?_
  intro j hj hl hu
  apply origin_chain_pay hp hj (by omega) (Nat.dvd_trans (divides hu) hd)
  intro i hi he
  have := Nat.le_of_dvd hj he
  exact hh i hi (by omega) (Nat.dvd_trans he hu)

end A211384Rounding
#print axioms A211384Rounding.origin_chain_pay
#print axioms A211384Rounding.origin_chain_mod
