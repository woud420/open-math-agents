import A211384Track22FiniteTieForceLength

/-!
# An explicit bound on the cofactor of every indispensable source
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_scale_beyond (hh : x^(k+1)≤(c*i)^(k+2)) (hc : c^((k+2)*(k+1))<x)
    (hx : 0<x) : x^k< i^(k+1) := by
  by_contra! he
  have h₁ := Nat.pow_le_pow_left hh (k+1)
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_pow] at h₁
  have h₂ := Nat.pow_le_pow_left he (k+2)
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm (k+1) (k+2)] at h₂
  have h₃ := Nat.lt_of_le_of_lt h₁ (Nat.mul_lt_mul_of_lt_of_le hc h₂
    (Nat.pow_pos (by by_contra! ht;rw [show i=0 by omega,Nat.mul_zero,
      Nat.zero_pow (by omega : 0<k+2)] at hh;exact Nat.not_lt_of_ge hh (Nat.pow_pos hx))))
  rw [←Nat.pow_succ',Nat.succ_eq_add_one,show k*(k+2)+1=(k+1)*(k+1) by ring] at h₃
  exact Nat.lt_irrefl _ h₃

def TieDeepTriple (p x b k : Nat) := ∃ (l : List Nat) (f t : Nat → Nat),
  3≤l.length ∧ l.Pairwise (· > ·) ∧
  (∀ i∈l, Removed p x i ∧ f i∣i ∧ IsPrime (t i) ∧ t i∣multiplier (p*f i) ∧
    t i∣K p x ∧ x^k<(f i)^(k+1) ∧ (x/f i)^(k+1)<x ∧
    t i∣residual (multiplier (p*f i)) (Nat.factorial b)) ∧
  (∀ i∈l, ∀ j∈l, i≠j →
    TieLargeMod p x b (f i) ∧ ¬f i∣j ∧ ¬f i∣f j ∧ t i≠t j ∧
    ∀ k, (x/j)^k∣x → (x/j)^k∣f i)

theorem tie_budget_fresh (hp : 0<p) (hx : 1<x) (hi : i∣x)
    (hc : (tieOffset p (k+1) 8)^((k+2)*(k+1))<x)
    (ht : IsPrime t) (hh : t∣residual (tieAt p x i) (tieBudget p x (k+1) 8)) :
    x^k< i^(k+1) ∧ (x/i)^(k+1)<x := by
  have hv := Nat.pos_of_dvd_of_pos hi (by omega : 0<x)
  have hg : ¬a (p*i)∣1*(tieBudget p x (k+1) 8*a x) := by
    rw [Nat.one_mul]
    intro hh'
    have ht' := (residual_spec (positive (Nat.mul_pos hp hv))).mpr hh'
    have h₁ := Nat.eq_one_of_dvd_one (Nat.dvd_trans hh
      ((residual_spec (tie_at_pos hp hv)).mpr (by rwa [Nat.one_mul])))
    have := ht.large
    omega
  have h₁ := tie_scale_beyond (tie_budget_miss hp hx hi hg) hc (by omega)
  refine ⟨h₁,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=i^(k+1))
  rw [←Nat.mul_pow,Nat.div_mul_cancel hi,@Nat.pow_succ' x k]
  exact Nat.mul_lt_mul_of_pos_left h₁ (by omega)

end A211384Rounding
#print axioms A211384Rounding.tie_scale_beyond
#print axioms A211384Rounding.tie_budget_fresh
