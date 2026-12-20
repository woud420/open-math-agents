import A211384Track22FiniteTieTotientSpike

/-!
# A linear reciprocal cofactor estimate when the totient ratio is controlled
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_totient_extend (_hi : 0< i) (hy : 0<y) : (y*i).totient≤y*i.totient := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hh : y=1
    · simp [hh]
    obtain ⟨r,hr,hd⟩ := prime_factor (by omega : 1<y)
    obtain ⟨j,hj⟩ := hd
    have h₁ := Nat.pos_of_mul_pos_left (by omega : 0<r*j)
    have h₂ := Nat.mul_le_mul_right j hr.large
    have h₃ := ih j (by omega) h₁
    rw [hj,Nat.mul_assoc,Nat.mul_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ h₃)
    by_cases hv : r∣j*i
    · rw [Nat.totient_mul_of_prime_of_dvd (prime_iff.mp hr) hv]
    rw [Nat.totient_mul_of_prime_of_not_dvd (prime_iff.mp hr) hv]
    exact Nat.mul_le_mul_right _ (Nat.sub_le ..)

theorem tie_totient_compare (hx : 0<x) (ht : i∣x) : x.totient≤x/i*i.totient := by
  have hi := Nat.pos_of_dvd_of_pos ht hx
  have hm := tie_totient_extend hi (Nat.div_pos (Nat.le_of_dvd hx ht) hi)
  rwa [Nat.div_mul_cancel ht] at hm

theorem TieTotientSurge.linear (h : TieTotientSurge p x v t k)
    (hx : 1<x) (hy : 0<y) (he : y*(t+1)*(x-x.totient)≤b*t*x.totient) :
    ∃ i e, 0< i ∧ i<x ∧ i∣x ∧ x^k< i^(k+1) ∧ (x/i)^(k+1)<x ∧
      e∣multiplier (p*i) ∧ e∣K p x ∧ a v^y<e^(b*(x/i)) := by
  obtain ⟨i,e,hi,hh,hd,h₁,h₂,h₃,h₄,h₅⟩ := h
  have hp := Nat.lt_of_le_of_lt (Nat.zero_le _) h₅
  have he' : 0<e := by
    by_contra! hh
    rw [show e=0 by omega,Nat.zero_pow (Nat.mul_pos (Nat.succ_pos t)
      (Nat.sub_pos_of_lt (tie_totient_strict hx)))] at hp
    omega
  refine ⟨i,e,hi,hh,hd,h₁,h₂,h₃,h₄,?_⟩
  have hl := Nat.pow_lt_pow_left h₅ hy.ne'
  rw [←Nat.pow_mul e,Nat.mul_comm _ y,←Nat.mul_assoc] at hl
  have hl := Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right he'
      (Nat.le_trans he (Nat.mul_le_mul_left _ (tie_totient_compare (by omega : 0<x) hd))))
  rw [←Nat.pow_mul,Nat.mul_comm _ y,Nat.pow_mul,show b*t*(x/i*i.totient)=
    b*(x/i)*(t*i.totient) by ring,Nat.pow_mul e] at hl
  exact Nat.lt_of_not_ge (fun h=>Nat.not_lt_of_ge (Nat.pow_le_pow_left h _) hl)

end A211384Rounding
#print axioms A211384Rounding.tie_totient_extend
#print axioms A211384Rounding.tie_totient_compare
#print axioms A211384Rounding.TieTotientSurge.linear
