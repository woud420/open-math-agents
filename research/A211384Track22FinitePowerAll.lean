import A211384Track22FinitePowerStrict

/-!
# Growth between arbitrary powers at a unit step

There is no restriction on the prime factors of any term. The strict
bound is available from any earlier power, not just the square.
-/

namespace A211384Rounding.PowerLoss

variable {p r t s m i k x n g d e b u z : ℕ}

theorem step_at_unit (hp : p.Prime) (hp₃ : 3 ≤ p)
    (hu : a n = a (n-1)+1) (hd : p-1 ∣ n-1) (hx : 0 < x) (hv : x ∣ n) :
    a x * a p ≤ a (x*p) := by
  have h₀ : (a n).Coprime (a (n-1)) := by
    rw [hu]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have h₁ := h₀.of_dvd (divides hv) (divides hd)
  have h₂ := prime_step (prime_iff.mpr hp) hp₃
  exact (lower hp.one_lt hx (by decide : 0 < 1)
    (show a (p-1) = 1 * (a p - 1) by omega)
    (Nat.one_mul (a x)).symm (by rwa [h₂,Nat.add_sub_cancel])).1

theorem single_chain (hp : p.Prime) (hp₃ : 3 ≤ p)
    (hu : a (p^k) = a (p^k-1)+1) (hle : d+e ≤ k) :
    a (p^d) * a p^e ≤ a (p^(d+e)) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hd : p-1 ∣ p^k-1 := by
      simpa using Nat.pow_sub_one_dvd_pow_sub_one p (Nat.one_dvd k)
    have hl := step_at_unit hp hp₃ hu hd (Nat.pow_pos hp.pos)
      (Nat.pow_dvd_pow p (by omega : d+e ≤ k))
    rw [← Nat.add_assoc d e 1,pow_succ (a p),← Nat.mul_assoc,pow_succ p]
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans hl

theorem wide_power (hp : 4*b^2 ≤ p) (hb : 1 ≤ b) (hi : 1 ≤ i) :
    (b * a (p^i))^2 < a (p^(2*i+1)) := by
  have h₀ : 1 ≤ b^2 := Nat.one_le_pow _ _ hb
  have hp₀ : 4 ≤ p := by omega
  have h₁ := Nat.le_pow (a:=p) hi
  have h₂ : b * a (p^i) ≤ a (b*p^i) := by
    have h₃ : ∀ c : ℕ, c * a (p^i) ≤ a (c*p^i) := by
      intro c
      induction c with
      | zero => simp only [Nat.zero_mul,Nat.zero_le]
      | succ c ih =>
        have hd₁ := divides (Nat.dvd_mul_left (p^i) c)
        have hd₂ := divides (Nat.dvd_mul_left (p^i) (c+1))
        have hh := strict_index (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self c)
          (Nat.pow_pos (n:=i) (by omega : 0 < p)))
        have hv := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) (Nat.dvd_sub hd₂ hd₁)
        change a (c*p^i) < a ((c+1)*p^i) at hh
        change a (p^i) ≤ a ((c+1)*p^i) - a (c*p^i) at hv
        rw [Nat.succ_mul c (a _)]
        omega
    exact h₃ b
  have h₃ : 2 ≤ b*p^i := by have := Nat.le_mul_of_pos_left (p^i) hb;omega
  have h₄ : 4*(b*p^i)^2 ≤ p^(2*i+1) := by
    rw [mul_pow,← Nat.mul_assoc,pow_succ' p (2*i),Nat.mul_comm 2 i,pow_mul p]
    exact Nat.mul_le_mul_right _ hp
  exact lt_of_le_of_lt (Nat.pow_le_pow_left h₂ 2) (four_square h₃ h₄)

/-- Starting at exponent i, d iterations reach (i+1)2^d-1.
Each iteration gains a square and a factor b². -/
theorem dyadic (hp : 4*b^2 ≤ p) (hb : 1 ≤ b) (hi : 1 ≤ i)
    (hd : 1 ≤ d) (he : u+1=(i+1)*2^d) :
    b^(2*(2^d-1)) * a (p^i)^(2^d) < a (p^u) := by
  induction d,hd using Nat.le_induction generalizing u with
  | base =>
    have hh := wide_power hp hb hi
    rw [mul_pow] at hh
    rw [show u=2*i+1 by omega]
    exact hh
  | succ d hd ih =>
    let v := (i+1)*2^d-1
    have h₀ := Nat.one_le_pow d 2 (by decide)
    have h₁ := Nat.le_mul_of_pos_right (i+1) h₀
    have hv : v+1=(i+1)*2^d := by unfold v;omega
    have hv₁ : 1 ≤ v := by omega
    have hv₂ : u=2*v+1 := by
      rw [pow_succ,← Nat.mul_assoc] at he
      omega
    have h₂ := Nat.pow_le_pow_left (Nat.mul_le_mul_left b (ih hv).le) 2
    rw [← Nat.mul_assoc,← pow_succ',mul_pow,← pow_mul,← pow_mul] at h₂
    have h₃ := lt_of_le_of_lt h₂ (wide_power hp hb hv₁)
    rw [hv₂,pow_succ 2 d,show 2*(2^d*2-1)=(2*(2^d-1)+1)*2 by omega]
    exact h₃

theorem all_exponents (hpp : p.Prime) (hp : 4*b^2 ≤ p) (hb : 1 ≤ b)
    (hi : 1 ≤ i) (hd : 1 ≤ d) (hle : (i+1)*2^d ≤ k+1)
    (hu : a (p^k) = a (p^k-1)+1) :
    b^(2*(2^d-1)) * a (p^i)^(2^d) * a p^(k+1-(i+1)*2^d) < a (p^k) := by
  let u := (i+1)*2^d-1
  have h₀ := Nat.le_mul_of_pos_right (i+1) (Nat.pow_pos (n:=d) (by decide : 0 < 2))
  have hv : u+1=(i+1)*2^d := by unfold u;omega
  have hv₁ : u+(k+1-(i+1)*2^d)=k := by omega
  have h₁ := Nat.one_le_pow 2 b hb
  have h₂ := single_chain hpp (by omega) hu hv₁.le
  rw [hv₁] at h₂
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (dyadic hp hb hi hd hv)
    (Nat.pow_pos (positive hpp.pos))) h₂

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.dyadic
#print axioms A211384Rounding.PowerLoss.all_exponents
