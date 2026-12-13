import A211384ABCPhiGcd

/-!
# An obstruction at the upper half index

The earlier rounding modulus W controls the product of the
increment at q and the quotient of the modulus at 2q by a(q).
Thus X ≤ 2 N³ W² whenever a(p+1) divides NX.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000


variable {p q N W : ℕ}

theorem half_bound (hp : p.Prime) (hq : 3≤q) (he : p+1=2*q)
    (hn : 0<N) (hd : a (p+1)∣N*a p)
    (hw : 0<W) (hw' : ∀ r ∈ q.primeFactors, a (gapDivisor q r) ∣ W) :
    a p≤2*N^3*W^2 := by
  obtain ⟨h₀,h₁⟩ := gap_divisors (by omega : 0<q) hw'
  have hf := pos (q-1) (by omega)
  have hE := pos q (by omega)
  have hg := Nat.gcd_pos_of_pos_left W hE
  obtain ⟨M,hM⟩ := Nat.dvd_lcm_left (a q) W
  have hm := Nat.pos_of_mul_pos_left (show 0<a q*M by rw [←hM];exact Nat.lcm_pos hE hw)
  have he' : (a q).gcd W*M=W := by
    apply Nat.eq_of_mul_eq_mul_left hE
    rw [mul_left_comm,←hM,Nat.gcd_mul_lcm]
  have h₂ : a q-a (q-1)≤(a q).gcd W := by
    refine le_trans ?_ (Nat.le_of_dvd hg h₀)
    apply Nat.sub_le_iff_le_add.mpr
    rw [add_comm _ (a (q-1))]
    rw [recurrence q hq,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have h₃ : a (p+1)≤a p+M*a q := by
    have hh := Nat.le_of_dvd (Nat.lcm_pos hE hw) h₁
    rw [hM,mul_comm (a q),←he] at hh
    refine le_trans ?_ (Nat.add_le_add_left hh _)
    rw [recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  obtain ⟨K,hK⟩ := term_dvd (show q-1∣p-1 from ⟨2,by omega⟩)
  rw [mul_comm] at hK
  have hk : 2≤K := by
    have := increasing (show q-1<p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1)<K*a (q-1) by omega)
  have h₄ := increasing (show q-1<q by omega)
  have h₅ := adjacent hk hf (Nat.sub_pos_of_lt h₄)
    (Nat.add_sub_of_le h₄.le).symm (show a p=K*a (q-1)+1 by
      rw [OMA.A211384.prime_increment _ (by omega) hp,hK])
    (increasing (Nat.lt_succ_self p)) (term_dvd (show q∣p+1 by rw [he];exact dvd_mul_left ..))
    hn hd h₃
  have h₆ := h₂.trans (Nat.le_self_pow (by decide : 2≠0) _)
  refine h₅.trans ((Nat.mul_le_mul_left _ h₆).trans_eq ?_)
  rw [mul_assoc,←mul_pow,mul_comm M,he']

#print axioms half_bound
end A211384Bridge.Phi
