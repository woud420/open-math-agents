import A211384WideLinear

/-!
# The half-index multiplier divides the power exponent

The factorization (Y+1)^m=Y(Yk+m)+1 makes the exponent available
without a factorization of Y. A prime anywhere in the lower interval
forces the multiplier, hence m, to be a multiple of three.
-/

namespace A211384Wide
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open Filter A211384BoxUpper
set_option exponentiation.threshold 5000
set_option maxHeartbeats 1800000

private theorem binomial (Y m : ℕ) :
    ∃ k : ℕ, (Y+1)^m=Y*(Y*k+m)+1 := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨(Y+1)*k+m,by rw [pow_succ,hk];ring⟩

theorem exponent_dvd {X Y u m : ℕ} (hx : X=Y+1) (hy : 0<Y)
    (hu : u∣Y) (hd : Y*u ∣ X^m-1) : u∣m := by
  obtain ⟨k,hk⟩ := binomial Y m
  rw [hx,hk,Nat.add_sub_cancel] at hd
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hu k)).mp
    (Nat.dvd_of_mul_dvd_mul_left hy hd)

theorem linear_prime {p i j u : ℕ} (hl : Linear p i j u)
    {n : ℕ} (hn : 3≤n) (hq : n.Prime) (h₀ : p*j<n) (h₁ : n≤p*j+j) : a i∣u := by
  have h₂ := term_dvd (dvd_mul_right i n)
  have h₃ := term_dvd (dvd_mul_right i (n-1))
  rw [hl n h₀.le h₁,OMA.A211384.prime_increment n hn hq,add_mul,one_mul] at h₂
  rw [hl (n-1) (by omega) (by omega)] at h₃
  exact (Nat.dvd_add_right h₃).mp h₂

theorem linear_power {p i j u m : ℕ} (hp : p.Prime) (hp' : 3≤p) (hi : p-1=i*j)
    (hd : i∣p+1) (hw : window p=a p)
    (hs : a (p^2)=a (p^2-1)+1) (ha : a (p^2)=a p^m) (hl : Linear p i j u) : u∣m := by
  have h₀ := OMA.A211384.prime_increment p hp' hp
  have h₁ := (linear_width hp' hi hw hs hl).2
  rw [h₀,Nat.add_sub_cancel] at h₁
  have h₂ := linear_top hp' hi hd hl
  rw [show a (p^2-1)=a p^m-1 by omega] at h₂
  exact exponent_dvd h₀ (pos _ (by omega)) ((dvd_mul_left ..).trans h₁) h₂

theorem half_exponent :
    ∀ᶠ p : ℕ in atTop, ∀ j m : ℕ, p.Prime → 3≤p → p-1=2*j →
      11≤ m → window p=a p → a (p^2)=a (p^2-1)+1 → a (p^2)=a p^m →
      let A := a (p^2)
      let X := a p
      let x := a (p*j)
      let y := a (p*j+j)
      (∃ u : ℕ, 2≤u ∧ u∣m ∧ a j*u∣X-1 ∧ Linear p 2 j u ∧
        (∀ n : ℕ, n.Prime → p*j<n → n≤p*j+j → 3∣u) ∧ A≤x*(m+1)) ∨
      ∃ K : ℕ, X<K ∧ x^2*K < (y-x)^2*A ∧ X^(499*m) < X^1000*K^4100 := by
  filter_upwards [perfect_gap] with p h j m hp hp' hi hm hw hs ha A X x y
  have hj : 0<j := by omega
  have hx := Nat.le_mul_of_pos_right p hj
  rcases h m hm hw ha j j ⟨2,by omega⟩ hj le_rfl with hf|hf
  · obtain ⟨u,hu,hl⟩ := constant_quotient hp' hi hw hf
    have h₁ := linear_power hp hp' hi (by omega) hw hs ha hl
    have h₂ := (linear_width hp' hi hw hs hl).2
    have h₃ := hl (p*j) le_rfl (by omega)
    have h₄ := SuperGrowth.increasing (show p*j<2*(p*j) by omega)
    have h₅ : 2≤u := by
      by_contra! he
      rw [show u=1 by omega,mul_one] at h₃
      omega
    refine .inl ⟨u,h₅,h₁,h₂,hl,fun n hn h₀ h₁ => ?_,?_⟩
    · exact (show 3 ∣ a 2 by decide).trans (linear_prime hl (by omega) hn h₀ h₁)
    have h₆ := Nat.mul_le_mul_left x (Nat.le_of_dvd (show 0< m by omega) h₁)
    have h₇ := SuperGrowth.increasing.monotone hx
    have h₈ : 2*(p*j)=p*(p-1) := by rw [hi];ring
    rw [h₈] at h₃
    rw [mul_add,mul_one]
    unfold window at hw
    dsimp [x,A] at *
    omega
  exact .inr hf

#print axioms half_exponent
end A211384Wide
