import A211384SuperTriplePlateauMoreBasic

/-!
# Product estimates from quotients at a prime square

For p just above y, round x up to a multiple pv of p. The square
estimate gives Q_p(p) ≥ a(p), so a failure of the product estimate
forces Q_p to fall along the multiples of p.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


variable {N v : ℕ}

def SquareLoss (p N : ℕ) : Prop :=
  ∃ q v : ℕ, q.Prime ∧ 0 < v ∧ p*q*(p*v) < N ∧ Q p (q*(p*v)) < Q p (p*v)

theorem square_loss (h : Q p (p*v) < Q p p) (hv : 0 < v) (hl : p*(p*v) < N) :
    SquareLoss p N := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    have he : v ≠ 1 := by rintro rfl; simp at h
    obtain ⟨q,hq,t,ht⟩ := Nat.exists_prime_and_dvd he
    subst v
    have ht₀ := Nat.pos_of_mul_pos_left hv
    have ht₁ : t < q*t := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt ht₀
    by_cases hd : Q p (p*t) < Q p p
    · exact ih t ht₁ hd ht₀ ((Nat.mul_le_mul_left p
        (Nat.mul_le_mul_left p ht₁.le)).trans_lt hl)
    exact ⟨q,t,hq,ht₀,by convert hl using 1; ring,by rw [mul_left_comm]; omega⟩

theorem test_square (hp : p.Prime) (hp₀ : 3 ≤ p) (hy : y < p)
    (hv : 0 < v) (hx : x ≤ p*v) (hl : p*(p*v) ≤ N) (hh : a N ≤ a x*a y) :
    Q p (p*v) < a p ∧ Q p (p*v) < Q p p := by
  have hs : a p ≤ Q p p := by
    apply Nat.le_of_mul_le_mul_right _ (apos hp.pos)
    rw [mul_Q, ←sq, ←sq]
    exact square hp₀ hp
  have hu := Nat.mul_pos hp.pos hv
  have hg : Q p (p*v) < a p := by
    apply Nat.lt_of_mul_lt_mul_right (a := a (p*v))
    rw [mul_Q,mul_comm (a p)]
    exact (increasing.monotone hl).trans_lt (hh.trans_lt
      ((Nat.mul_le_mul_right _ (increasing.monotone hx)).trans_lt
        (Nat.mul_lt_mul_of_pos_left (increasing hy) (apos hu))))
  exact ⟨hg,hg.trans_le hs⟩

theorem short_primes {K : ℕ} (hk : 0<K) :
    ∀ᶠ x : ℕ in atTop, ∃ f : Fin K ↪ ℕ, ∀ i, (f i).Prime ∧ x < f i ∧
      100*f i ≤ 101*x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (prime_block (by omega : 0 < 200*K) K)
  filter_upwards [eventually_ge_atTop (200*K*(N+202))] with x hx
  let b := x/(200*K)
  have hb : N+202 ≤ b := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  obtain ⟨f,hf⟩ := hN (b+1) (by omega)
  refine ⟨f,fun i => ⟨(hf i).1,(Nat.lt_mul_div_succ x (by omega)).trans (hf i).2.1,?_⟩⟩
  have h₁ := (hf i).2.2
  rw [show 200*K+K=201*K by omega,mul_add,mul_one,mul_assoc] at h₁
  have h₂ : 200*K*b ≤ x := Nat.mul_div_le ..
  rw [mul_assoc] at h₂
  have h₃ : 202*K ≤ K*b := by rw [mul_comm];exact Nat.mul_le_mul_left K (by omega)
  omega

theorem small_square :
    ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, y ≤ x → 3*x ≤ 5*y →
      ∀ N : ℕ, 7*(x*y) ≤ 4*N → a x * a y < a N := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (short_primes (by decide : 0<1))
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 3] with y hy hy₀
  intro x hx h N hN
  obtain ⟨f,hf⟩ := hM x (hy.trans hx)
  obtain ⟨hp,hl,hu⟩ := hf 0
  have he : f 0 ^ 2 ≤ N := by
    nlinarith only [Nat.pow_le_pow_left hu 2,Nat.mul_le_mul_left x h,hN]
  have hh := (square (by omega) hp).trans (increasing.monotone he)
  rw [sq] at hh
  exact ((Nat.mul_lt_mul_of_pos_right (increasing hl) (apos (by omega : 0<y))).trans_le
    (Nat.mul_le_mul_left _ (increasing.monotone (hx.trans hl.le)))).trans_le hh

theorem spread (hx : 5*y ≤ 3*x) (hN : 7*(x*y) ≤ 4*N)
    (hy : y < p) (hu : 100*p ≤ 101*y) (hp : p.Prime)
    (hh : a N ≤ a x*a y) :
    SquareLoss p N := by
  let v := x/p+1
  have h₁ : x < p*v := Nat.lt_mul_div_succ _ hp.pos
  have h₂ : p*v ≤ x+p := by
    unfold v
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have h₃ : p*(p*v) < N := by
    have h₀ := hp.pos
    have h₀' : 0 < x*y := Nat.mul_pos (by omega) (by omega)
    nlinarith only [h₀',Nat.mul_le_mul_left p h₂, Nat.mul_le_mul_right x hu,
      Nat.pow_le_pow_left hu 2, Nat.mul_le_mul_right y hx,hN]
  exact square_loss (test_square hp (by have := hp.two_le;omega) hy
    (Nat.succ_pos _) h₁.le h₃.le hh).2 (Nat.succ_pos _) h₃

theorem many_losses {K : ℕ} (hk : 0 < K) :
    ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, y ≤ x → ∀ N : ℕ, 7*(x*y) ≤ 4*N →
      a N ≤ a x*a y → ∃ f : Fin K ↪ ℕ, ∀ i, (f i).Prime ∧ y < f i ∧
        100*f i ≤ 101*y ∧ SquareLoss (f i) N := by
  filter_upwards [short_primes hk,small_square] with y hy hs
  intro x hx N hN hh
  have hn : 5*y ≤ 3*x := le_of_not_gt fun h => hh.not_gt (hs x hx h.le N hN)
  obtain ⟨f,hf⟩ := hy
  exact ⟨f,fun i => ⟨(hf i).1,(hf i).2.1,(hf i).2.2,
    spread hn hN (hf i).2.1 (hf i).2.2 (hf i).1 hh⟩⟩

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.many_losses
