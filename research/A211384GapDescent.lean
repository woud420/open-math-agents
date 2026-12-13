import A211384SquareInterval

/-!
# Descent or amplification with unrestricted sequence values

Let k divide n and k−1 divide n−1. If n gives a unit step then
a(n)−a(n−k) = m a(k) with m(a(k)−a(k−1)) ≡ 1 modulo a(k−1).
Thus either m=1 and k gives a unit step, or the gap at n across
the last k indices has an explicit lower bound. At k=p², the latter
bound exceeds a(p) a(p²) without requiring a prime-power term.
-/

namespace A211384GapDescent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1000000

theorem short {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    a (p^2) = a (p*(p-1)) + a p ↔
    a (p^2-1) = a (p*(p-1)) + a (p-1) := by
  have hx := OMA.A211384.prime_increment p hp3 hp
  have hp2 : 3 ≤ p^2 := by nlinarith
  have hi := increasing (show p^2-1 < p^2 by omega)
  constructor
  · intro h
    obtain ⟨T,hT,hw⟩ := A211384SquareInterval.width hp3
    have ht := Nat.le_mul_of_pos_right (a (p-1)) hT
    omega
  intro h
  have hu := (A211384SquareInterval.criterion hp hp3 (T:=1) (by decide)
    (by rwa [mul_one])).mpr (by simp)
  omega

theorem equality {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) :
    a (p^2) = a (p^2-1)+1 := by
  have hx := OMA.A211384.prime_increment p hp3 hp
  have hc := (A211384Strict.product hp.one_lt hp hp3 (dvd_refl _)).2
    (by simpa [sq] using he.symm)
  rw [show p*p-p=p*(p-1) by rw [Nat.mul_sub,mul_one]] at hc
  have hs : a (p^2) = a (p*(p-1))+a p := by
    rw [he,hc,hx,Nat.add_sub_cancel,sq]
    ring
  have hb := (short hp hp3).mp hs
  omega

private theorem factors {k n : ℕ} (hk : 2 ≤ k) (hlt : k < n)
    (hd : k ∣ n) (he : k-1 ∣ n-1) :
    k ∣ n-k ∧ k-1 ∣ n-k ∧ a (n-k) < a n := by
  have hh := Nat.dvd_sub he (dvd_refl (k-1))
  rw [show n-1-(k-1)=n-k by omega] at hh
  exact ⟨Nat.dvd_sub hd dvd_rfl,hh,increasing (by omega)⟩

theorem multiplier {k n : ℕ} (hk : 2 ≤ k) (hlt : k < n)
    (hd : k ∣ n) (he : k-1 ∣ n-1) (hu : a n = a (n-1)+1) :
    (a k).Coprime (a (k-1)) ∧ a k*a (k-1) ∣ a (n-k) ∧
    ∃ m : ℕ, 0 < m ∧ a n = a (n-k)+a k*m ∧
      a (k-1) ∣ (a k-a (k-1))*m-1 := by
  obtain ⟨h₁,h₂,h₃⟩ := factors hk hlt hd he
  have hx := term_dvd hd
  have hy := term_dvd he
  have hc : (a k).Coprime (a (k-1)) := by
    have h : (a n).Coprime (a (n-1)) := by
      rw [hu,Nat.coprime_self_add_left]
      exact Nat.coprime_one_left _
    exact (h.coprime_dvd_left hx).coprime_dvd_right hy
  refine ⟨hc,hc.mul_dvd_of_dvd_of_dvd (term_dvd h₁) (term_dvd h₂),?_⟩
  obtain ⟨m,hm⟩ := Nat.dvd_sub hx (term_dvd h₁)
  have hm0 := Nat.pos_of_mul_pos_left (show 0 < a k*m by omega)
  have hg := increasing (show k-1 < k by omega)
  have hg0 : 0 < (a k-a (k-1))*m := Nat.mul_pos (by omega) hm0
  have h₄ : a (n-1) = a (n-k)+a (k-1)*m + ((a k-a (k-1))*m-1) := by
    rw [Nat.sub_mul] at hg0 ⊢
    omega
  rw [h₄,Nat.dvd_add_right (dvd_add (term_dvd h₂) (dvd_mul_right ..))] at hy
  exact ⟨m,hm0,by omega,hy⟩

theorem alternative {k n : ℕ} (hk : 2 ≤ k) (hlt : k < n)
    (hd : k ∣ n) (he : k-1 ∣ n-1) (hu : a n = a (n-1)+1) :
    (a k = a (k-1)+1 ∧ a n = a (n-k)+a k) ∨
    ∃ m : ℕ, 0 < m ∧ a n = a (n-k)+a k*m ∧
      a (k-1)+1 ≤ (a k-a (k-1))*m := by
  obtain ⟨_,_,m,hm,hA,hg⟩ := multiplier hk hlt hd he hu
  have hi := increasing (show k-1 < k by omega)
  rcases eq_or_ne ((a k-a (k-1))*m) 1 with h|h
  · have h₁ := Nat.le_mul_of_pos_right (a k-a (k-1)) hm
    have h₂ : m = 1 := by
      have := Nat.le_mul_of_pos_left m (show 0 < a k-a (k-1) by omega)
      omega
    left
    rw [h₂,mul_one] at hA
    exact ⟨by omega,hA⟩
  right
  have h₀ := Nat.mul_pos (show 0 < a k-a (k-1) by omega) hm
  have := Nat.le_of_dvd (show 0 < (a k-a (k-1))*m-1 by omega) hg
  exact ⟨m,hm,hA,by omega⟩

theorem square {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hlt : p^2 < n)
    (hd : p^2 ∣ n) (he : p^2-1 ∣ n-1) (hu : a n = a (n-1)+1) :
    (a (p^2) = a (p^2-1)+1 ∧ a n = a (n-p^2)+a (p^2)) ∨
    a (n-p^2)+a (p^2)*a p < a n := by
  have hp2 : 3 ≤ p^2 := by nlinarith
  rcases alternative (by omega) hlt hd he hu with h|⟨m,_,hA,hg⟩
  · exact Or.inl h
  right
  have step := step_bound (p^2) hp2
  rw [show modulus (p^2) = a p by simpa [modulus] using prime_power_lcm (k:=1) hp] at step
  have hx := OMA.A211384.prime_increment p hp3 hp
  have hm : a p < m := by
    by_contra! h
    have hle := Nat.mul_le_mul (show a (p^2)-a (p^2-1) ≤ a p by omega) h
    rw [← sq] at hle
    obtain ⟨T,hT,hw⟩ := A211384SquareInterval.width hp3
    have hL := Nat.le_mul_of_pos_right (a (p-1)) hT
    have hcop : (a p).Coprime (a (p-1)) := by
      rw [hx,Nat.coprime_self_add_left]
      exact Nat.coprime_one_left _
    have hc := Nat.le_of_dvd (positive _ (Nat.mul_pos hp.pos (by omega : 0 < p-1)))
      (hcop.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right p (p-1)))
        (term_dvd (dvd_mul_left (p-1) p)))
    have hl : a p*a (p-1)+a (p-1)+1 = (a p)^2 := by rw [hx]; ring
    have hf : a (p^2-1) = a (p*(p-1))+a (p-1) := by omega
    have hsf := (short hp hp3).mpr hf
    rw [show a (p^2)-a (p^2-1)=1 by omega,one_mul] at hg
    have hx' : p ≤ a p := increasing.id_le p
    have : a p < (a p)^2 := by nlinarith
    omega
  rw [hA]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hm (positive _ (by omega))) _

/-- At a minimal counterexample an aligned square p² cannot yield
the shorter interval, apart from the known exception p=5. -/
theorem minimal {p n : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hlt : p^2 < n)
    (hd : p^2 ∣ n) (he : p^2-1 ∣ n-1) (hu : a n = a (n-1)+1)
    (hmin : ∀ j : ℕ, 26 ≤ j → j < n → ¬ j.Prime → a j ≠ a (j-1)+1) :
    a (n-p^2)+a (p^2)*a p < a n := by
  apply (square hp (by omega) hlt hd he hu).resolve_left
  rintro ⟨h,_⟩
  apply hmin _ (by nlinarith) hlt _ h
  intro h'
  have hdiv := (Nat.dvd_prime h').mp (dvd_pow_self p (by decide : 2 ≠ 0))
  have : p < p^2 := by nlinarith
  omega

theorem even_power {p k : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hk : 2 ≤ k)
    (hu : a (p^(2*k)) = a (p^(2*k)-1)+1)
    (hmin : ∀ j : ℕ, 26 ≤ j → j < p^(2*k) → ¬ j.Prime → a j ≠ a (j-1)+1) :
    a (p^(2*k)-p^2)+a (p^2)*a p < a (p^(2*k)) :=
  minimal hp hp7 (Nat.pow_lt_pow_right hp.one_lt (by omega))
    (pow_dvd_pow p (by omega)) (Nat.pow_sub_one_dvd_pow_sub_one p (dvd_mul_right 2 k)) hu hmin

end A211384GapDescent
