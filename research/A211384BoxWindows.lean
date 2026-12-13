import A211384Super

/-!
# Unconditional intervals of large square growth

For every fixed d ≥ 2 there are arbitrarily large powers of two N,T
with (log₂ T)^d ≥ (log₂ N)^(d−1) and a(N²) > T a(TN)². In particular
the square bound a(n²) > T a(n)² holds simultaneously for N ≤ n ≤ TN.
The estimates use superpolynomial growth and monotonicity only.

The base exponent j_i is 2^i plus a correction that halves relative to
2^i every d steps. The correction pays both for enlarging the interval
and for the extra factor T at each step of the iteration.
-/

namespace A211384BoxWindows
open Filter SuperGrowth OMA.S_oeis_a211384

private def k (d i : ℕ) := 2^(i-i/d)
private def c (d i : ℕ) := (4*d-2*(i%d))*k d i
private def j (d i : ℕ) := 2^i+c d i
private def N (d i : ℕ) := 2^(j d i)
private def T (d i : ℕ) := 2^(2*k d i)

private theorem change_index {d : ℕ} (hd : 0 < d) (i : ℕ) :
    c d (i+1)+2*k d (i+1) ≤ 2*c d i := by
  have hr := Nat.mod_lt i hd
  have hi := Nat.div_le_self i d
  have ht := Nat.div_add_mod i d
  unfold c
  by_cases h : i%d+1=d
  · have hh : i+1=d*(i/d+1) := by rw [mul_add,mul_one];omega
    have hr' : (i+1)%d=0 := by rw [hh,Nat.mul_mod_right]
    have hi' : (i+1)/d=i/d+1 := by rw [hh,Nat.mul_div_cancel_left _ hd]
    have hk : k d (i+1)=k d i := by unfold k;rw [hi',Nat.add_sub_add_right]
    rw [hr',hk,←add_mul,←mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hh : i+1=i%d+1+d*(i/d) := by omega
  have hr' : (i+1)%d=i%d+1 := by
    rw [hh,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have hi' : (i+1)/d=i/d := by
    rw [hh,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt (by omega),zero_add]
  have hk : k d (i+1)=2*k d i := by
    unfold k
    rw [hi',show i+1-i/d=i-i/d+1 by omega,pow_succ']
  rw [hr',hk,←add_mul,←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem spread {d i : ℕ} (hd : 2 ≤ d) (hi : 4*d*d ≤ i) :
    (Nat.log 2 (N d i))^(d-1) ≤ (Nat.log 2 (T d i))^d := by
  have h₀ : 0 < d := by omega
  have h₁ : 4*d ≤ i/d := (Nat.le_div_iff_mul_le h₀).mpr hi
  have h₂ : 4*d ≤ 2^(i/d) := h₁.trans (Nat.lt_two_pow_self (n:=i/d)).le
  have h₃ : c d i ≤ 2^i := by
    have hv := Nat.div_le_self i d
    exact (Nat.mul_le_mul_right (k d i) ((Nat.sub_le _ _).trans h₂)).trans
      (by unfold k; rw [←pow_add,Nat.add_sub_of_le hv])
  have h₄ : j d i ≤ 2*2^i := by unfold j; omega
  have hi' : i/d*d ≤ i := Nat.div_mul_le_self ..
  have h₅ : i*(d-1) ≤ (i-i/d)*d := by
    rw [Nat.mul_sub,Nat.sub_mul,mul_one]
    omega
  unfold N T
  rw [Nat.log_pow (by decide),Nat.log_pow (by decide)]
  apply (Nat.pow_le_pow_left h₄ _).trans
  rw [mul_pow,mul_pow,k,←pow_mul,←pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
    (Nat.pow_le_pow_right (by decide) h₅)


private theorem size (d i : ℕ) :
    i < N d i ∧ 2^(2^i) ≤ N d i := by
  have he : 2^(2^i) ≤ N d i := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  exact ⟨(Nat.lt_two_pow_self (n:=i)).trans ((Nat.lt_two_pow_self (n:=2^i)).trans_le he),he⟩

private theorem no_tail {d I : ℕ} (hd : 0<d)
    (hf : ∀ i, I ≤ i → a (N d i ^ 2) ≤ T d i * a (T d i * N d i) ^ 2) : False := by
  let K := a (N d I ^ 2) * 2^c d I
  have hcap (i : ℕ) (hi : I ≤ i) : a (N d i ^ 2) * 2^c d i ≤ K^(2^i) := by
    induction i, hi using Nat.le_induction with
    | base => exact Nat.le_self_pow (by positivity) K
    | succ i hi ih =>
      have h₀ := change_index hd i
      have h₁ : T d (i+1)*N d (i+1) ≤ N d i ^ 2 := by
        unfold T N j
        rw [←pow_add,←pow_mul,pow_succ',mul_comm _ 2]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h₂ : T d (i+1) * 2^c d (i+1) ≤ (2^c d i)^2 := by
        unfold T
        rw [←pow_add,←pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ 2 i, pow_mul]
      refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
      rw [mul_pow]
      apply (Nat.mul_le_mul_right _ (hf (i+1) (by omega))).trans
      rw [mul_comm (T d (i+1)),mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (increasing.monotone h₁) _) h₂
  obtain ⟨M,hM⟩ := eventually_atTop.mp (superpolynomial K)
  let i := I+M
  have h₁ := (size d i).1
  have h₂ := Nat.le_self_pow (by decide : 2≠0) (N d i)
  have h₃ : M ≤ N d i ^ 2 := (show M ≤ i by unfold i;omega).trans (h₁.le.trans h₂)
  have h₄ : K^(2^i) ≤ (N d i ^ 2)^K := by
    have h₄' : K^(2^i) ≤ (2^K)^(2^i) :=
      Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=K)).le _
    rw [←pow_mul,mul_comm K,pow_mul] at h₄'
    exact h₄'.trans (Nat.pow_le_pow_left ((size d i).2.trans h₂) _)
  exact (hM _ h₃).not_ge ((Nat.le_mul_of_pos_right _ (show 0<2^c d i by positivity)).trans
    ((hcap i (by unfold i;omega)).trans h₄))

theorem window {d : ℕ} (hd : 2 ≤ d) (B : ℕ) :
    ∃ n t : ℕ, B < n ∧ 1 < t ∧ (Nat.log 2 n)^(d-1) ≤ (Nat.log 2 t)^d ∧
      t * a (t*n)^2 < a (n^2) ∧ ∀ m : ℕ, n ≤ m → m ≤ t*n → t*a m ^ 2 < a (m^2) := by
  by_contra! hn
  refine no_tail (d:=d) (I:=B+4*d*d) (by omega) ?_
  intro i hi
  have h₁ : B < N d i := (show B ≤ i by omega).trans_lt (size d i).1
  have h₂ : 1 < T d i := Nat.one_lt_pow (by unfold k; positivity) (by decide)
  by_contra! h
  obtain ⟨m,hl,hu,h₀⟩ := hn (N d i) (T d i) h₁ h₂ (spread hd (by omega)) h
  exact (h₀.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (increasing.monotone hu) _))).not_gt
    (h.trans_le (increasing.monotone (Nat.pow_le_pow_left hl _)))

end A211384BoxWindows

#print axioms A211384BoxWindows.window
