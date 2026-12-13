import A211384BoxColorGrowth

/-!
# Polynomial gains across long intervals

Starting at j₀=16 we double the exponent at each step, reserving
floor(jᵢ/(4(i+1))) places to widen the next interval. The potential
i jᵢ pays for a polynomial gain at each step. If all sufficiently late
intervals fail, the upper bound is incompatible with the color bound.
-/

namespace A211384Polynomial
open Filter SuperGrowth OMA.S_oeis_a211384
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1100000

private def j : ℕ → ℕ
  | 0 => 16
  | i+1 => 2*j i - j i/(4*(i+1))

private def m (i : ℕ) := j i/(4*(i+1))
private def N (i : ℕ) := 2^j i
private def T (i : ℕ) := 2^m i

private theorem step (i : ℕ) :
    j (i+1)+m i = 2*j i ∧ 4*(i+1)*m i ≤ j i := by
  have h : m i ≤ j i := Nat.div_le_self ..
  exact ⟨by rw [j]; change 2*j i - m i + m i = _;omega, Nat.mul_div_le ..⟩

private theorem size (i : ℕ) : 8*(i+2) ≤ j i := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨h₁,h₂⟩ := step i
    have h₃ : 4*m i ≤ j i :=
      (Nat.mul_le_mul_right _ (show 4 ≤ 4*(i+1) by omega)).trans h₂
    by_cases he : i = 0
    · subst i;decide
    omega

private theorem lower (i : ℕ) : (2^i)^2 ≤ (i+1)*(j i)^2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨h₁,h₂⟩ := step i
    have h₃ : (i+2)*(2*m i) ≤ j i :=
      (show (i+2)*(2*m i) = ((i+2)*2)*m i by ring) ▸
        (Nat.mul_le_mul_right (m i) (by omega : (i+2)*2 ≤ 4*(i+1))).trans h₂
    rw [pow_succ 2 i,mul_pow]
    have h₄ := Nat.mul_le_mul_right (j i) h₃
    have h₅ := congrArg (fun x : ℕ => (i+2)*x^2) h₁
    have h₆ := congrArg (fun x : ℕ => (i+2)*x*m i) h₁
    have h₇ := Nat.zero_le ((i+2)*m i^2)
    nlinarith only [ih,h₄,h₅,h₆,h₇]

private theorem small (i : ℕ) : 2^i ≤ (j i)^2 := by
  have h₁ := lower i
  have h₂ := size i
  have h₃ : i+1 ≤ (j i)^2 := le_trans (by omega : i+1 ≤ j i) (Nat.le_self_pow (by decide) _)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [sq ((j i)^2)]
  exact h₁.trans (Nat.mul_le_mul_right _ h₃)

private theorem width (i : ℕ) :
    N (i+1)*T i = N i^2 ∧ N (i+1) ≤ T i ^ (32*(Nat.log 2 (Nat.log 2 (N (i+1)))+1)) := by
  obtain ⟨h₁,h₂⟩ := step i
  have h₃ := size i
  have h₄ : 1 ≤ m i := (Nat.le_div_iff_mul_le (by omega : 0<4*(i+1))).mpr (by omega)
  have h₅ : j i < 4*(i+1)*(m i+1) := Nat.lt_mul_div_succ _ (by omega)
  have h₆ : j (i+1) ≤ 16*(i+1)*m i := by
    have h₆' := Nat.mul_le_mul_left (4*(i+1)) (by omega : m i+1 ≤ 2*m i)
    nlinarith only [h₁,h₅,h₆']
  have h₇ := Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) (j (i+1))
  have h₈ := (small (i+1)).trans (Nat.pow_le_pow_left h₇.le 2)
  rw [←pow_mul] at h₈
  have h₉ := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp h₈
  unfold N T
  constructor
  · rw [←pow_add,←pow_mul,h₁,mul_comm _ 2]
  rw [Nat.log_pow (by decide),←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_comm (m i)]
  exact h₆.trans (Nat.mul_le_mul_right _ (by omega))


private theorem potential (i : ℕ) :
    j i + 2*(i*j i) ≤ (i+1)*j (i+1) := by
  obtain ⟨h₁,h₂⟩ := step i
  have h₃ := congrArg (fun x => (i+1)*x) h₁
  nlinarith only [h₂,h₃,Nat.zero_le (j i)]

private theorem constant {C i : ℕ} (hi : 2*C^2+1 ≤ i) :
    C*2^i ≤ i*j i := by
  have h₁ := Nat.mul_le_mul_right (i+1) (by omega : 2*C^2 ≤ i)
  have h₂ := Nat.mul_le_mul_left i (by omega : i+1 ≤ 2*i)
  have h₃ : C^2*(i+1) ≤ i^2 := by nlinarith only [h₁,h₂]
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,mul_pow]
  exact (Nat.mul_le_mul_left _ (lower i)).trans
    (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ h₃)

private theorem index (i : ℕ) : i ≤ N i ∧ i ≤ T i := by
  have hs := size i
  have hn : i ≤ N i := le_trans (by omega : i ≤ j i) (Nat.lt_two_pow_self (n:=j i)).le
  have h₁ : i ≤ m i := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<4*(i+1))).mpr
    clear hs hn
    induction i with
    | zero => decide
    | succ i ih =>
      by_cases he : i < 3
      · interval_cases i <;> decide
      obtain ⟨h₂,h₃⟩ := step i
      have h₄ : 4*m i ≤ j i :=
        (Nat.mul_le_mul_right _ (show 4 ≤ 4*(i+1) by omega)).trans h₃
      nlinarith only [h₂,h₄,ih,Nat.mul_le_mul_right (i+1) (by omega : 8 ≤ 3*i)]
  exact ⟨hn,h₁.trans (Nat.lt_two_pow_self (n:=m i)).le⟩

private theorem no_tail {I : ℕ}
    (hf : ∀ i : ℕ, I ≤ i →
      a (N (i+1)^2)^1048576 ≤ N i^2 * (a (N i^2)^1048576)^2) : False := by
  let C := a (N I^2)^1048576
  have hcap (i : ℕ) (hi : I ≤ i) :
      a (N i^2)^1048576 ≤ 2^(C*2^i+2*(i*j i)) := by
    induction i, hi using Nat.le_induction with
    | base =>
      apply (Nat.lt_two_pow_self (n:=C)).le.trans
      apply Nat.pow_le_pow_right (by decide)
      exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_add_right ..)
    | succ i hi ih =>
      apply (hf i hi).trans
      apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih 2)).trans
      unfold N
      rw [←pow_mul,←pow_mul,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [pow_succ 2 i,←mul_assoc C]
      have := potential i
      omega
  obtain ⟨M,hM⟩ := eventually_atTop.mp A211384Color.growth
  let i := I+M+2*C^2+1
  have hi : I ≤ i := by unfold i;omega
  have h₁ : M ≤ N i^2 := (le_trans (by unfold i;omega : M ≤ i) (index i).1).trans
    (Nat.le_self_pow (by decide) _)
  have h₂ := hM _ h₁
  have h₃ : Nat.log 2 (N i^2) = j i*2 := by
    unfold N
    rw [←pow_mul,Nat.log_pow (by decide)]
  rw [h₃] at h₂
  have h₄ : 2^i ≤ (j i*2)^2 := (small i).trans (Nat.pow_le_pow_left (by omega) 2)
  have h₅ := Nat.pow_le_pow_left h₄ (j i*2*2)
  rw [←pow_mul 2 i,←pow_mul,show 2*(j i*2*2) = j i*2 * 4 by omega,
    pow_mul (j i*2)] at h₅
  have h₆ := h₅.trans (Nat.pow_le_pow_left h₂ 4)
  rw [←pow_mul (a _),show 262144*4=1048576 by decide] at h₆
  have h₇ := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (h₆.trans (hcap i hi))
  have h₈ := constant (show 2*C^2+1 ≤ i by unfold i;omega)
  have h₉ : 0 < i*j i := Nat.mul_pos (by unfold i;omega) (by have := size i;omega)
  nlinarith only [h₇,h₈,h₉]


theorem window (B : ℕ) :
    ∃ n t : ℕ, B ≤ n ∧ B ≤ t ∧ n ≤ t^(32*(Nat.log 2 (Nat.log 2 n)+1)) ∧
      ∀ u : ℕ, n ≤ u → u ≤ n*t → u*(a u^1048576)^2 < a (u^2)^1048576 := by
  obtain ⟨i,hi,h⟩ : ∃ i, B ≤ i ∧
      N i^2 * (a (N i^2)^1048576)^2 < a (N (i+1)^2)^1048576 := by
    by_contra! hn
    exact no_tail hn
  obtain ⟨h₁,h₂⟩ := width i
  refine ⟨N (i+1),T i,(by omega : B ≤ i+1).trans (index _).1,
    hi.trans (index i).2,h₂,?_⟩
  intro u hu hu'
  rw [h₁] at hu'
  exact (Nat.mul_le_mul hu' (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (increasing.monotone hu') _) _)).trans_lt
      (h.trans_le (Nat.pow_le_pow_left
        (increasing.monotone (Nat.pow_le_pow_left hu _)) _))

end A211384Polynomial
#print axioms A211384Polynomial.window
