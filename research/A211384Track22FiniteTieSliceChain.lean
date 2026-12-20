import A211384Track22FiniteTieSlicePower

/-!
# A common multiple of the greedy multipliers costs only one factor per chain level
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_chain_limit (hp : IsPrime p) (hx : 0<x) (hn : x<2^n) (hd : a x∣d)
    (hh : ∀ i, 0< i → i∣x → ¬a (p*i)∣d → multiplier (p*i)∣b) :
    a (p*x)∣b^n*d := by
  induction n generalizing x with
  | zero => rw [Nat.pow_zero] at hn;omega
  | succ n ih =>
    by_cases he : a (p*x)∣d
    · exact Nat.dvd_trans he (Nat.dvd_mul_left ..)
    have hm := hh x hx (Nat.dvd_refl _) he
    have hp' := hp.large
    have hv := Nat.mul_pos (show 0<p by omega) hx
    rw [←multiplier_eq hv,Nat.pow_succ',Nat.mul_assoc]
    apply Nat.mul_dvd_mul hm
    refine tie_fund_mod hp hx (Nat.dvd_trans hd (Nat.dvd_mul_left ..)) ?_
    intro j hj hl hu
    obtain ⟨r,y,hr,hy,he⟩ := prime_deletion hl hu
    have h₁ := Nat.mul_le_mul_right y hr.large
    have h₂ := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0<r*y)) he
    rw [Nat.pow_succ'] at hn
    exact ih hj (by omega) (Nat.dvd_trans (divides hu) hd)
      (fun i hi he=>hh i hi (Nat.dvd_trans he hu))

theorem tie_chain_top (hp : IsPrime p) (hx : 0<x) (hn : x<2^n) (hd : a x∣d)
    (hh : ∀ i, 0< i → i<x → i∣x → ¬a (p*i)∣d → multiplier (p*i)∣b) :
    modulus (p*x)∣b^n*d := by
  refine tie_fund_mod hp hx (Nat.dvd_trans hd (Nat.dvd_mul_left ..)) ?_
  intro j hj hl hu
  apply tie_chain_limit hp hj (by omega) (Nat.dvd_trans (divides hu) hd)
  intro i hi he
  have := Nat.le_of_dvd hj he
  exact hh i hi (by omega) (Nat.dvd_trans he hu)

theorem tie_chain_power (hx : 0<x) (hb : b≤2^k) :
    b^(x.log2+1)≤b*x^k := by
  rw [Nat.pow_succ']
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.pow_le_pow_left hb _)
  rw [←Nat.pow_mul,Nat.mul_comm k,Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _

end A211384Rounding
#print axioms A211384Rounding.tie_chain_limit
#print axioms A211384Rounding.tie_chain_top
#print axioms A211384Rounding.tie_chain_power
