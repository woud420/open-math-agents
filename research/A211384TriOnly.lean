import A211384TriPowers

/-!
# Small doubling quotients require a crossing along an odd prime
-/

namespace A211384Tri
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Edge A211384Prong
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000

variable {n N : ℕ}

def limit (n : ℕ) : ℕ := if 2∣n then 4 else 6

def OddCross (N : ℕ) : Prop := ∃ q z : ℕ, q.Prime ∧ q≠2 ∧ 8≤z ∧ q*z≤N ∧
  mult 2 (q*z) < limit z ∧ limit z ≤ mult 2 z

private theorem power_or_short (hn : 50≤n) (hp : ¬n.Prime)
    (ha : ∀ q z : ℕ, q.Prime → q≠2 → n=q*z → z<8)
    (hb : ∀ k : ℕ, n≠2^k) : ∃ p : ℕ, p.Prime ∧ (n=2*p ∨ n=4*p) := by
  have h₁ : ∃ p, p.Prime ∧ p∣n ∧ p≠2 := by
    by_contra! h'
    exact hb _ (Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (h' _))
  obtain ⟨p,hp',⟨d,hd⟩,h₃⟩ := h₁
  have h₄ := ha p d hp' h₃ hd
  have h₅ := Nat.pos_of_mul_pos_left (show 0<p*d by omega)
  have h₆ : 8≤p := by
    by_contra! h'
    have := Nat.mul_le_mul (show p≤7 by omega) (show d≤7 by omega)
    omega
  have h₇ : d≠1 := by
    intro h'
    rw [hd,h',mul_one] at hp
    exact hp hp'
  have h₈ : d=2 ∨ d=4 := by
    by_contra! h'
    have h₁₀ : ∃ r : ℕ, r.Prime ∧ r∣d ∧ r≠2 := by
      rcases (show d=3 ∨ d=5 ∨ d=6 ∨ d=7 by omega) with h|h|h|h <;> rw [h] <;>
        first | exact ⟨3,by decide,by decide,by decide⟩ | exact ⟨5,by decide,by decide,by decide⟩
              | exact ⟨7,by decide,by decide,by decide⟩
    obtain ⟨r,hr,⟨s,hs⟩,hr'⟩ := h₁₀
    have hh := ha r (p*s) hr hr' (by rw [hd,hs,mul_left_comm p])
    have hh' := Nat.le_mul_of_pos_right p (Nat.pos_of_mul_pos_left (show 0<r*s by omega))
    omega
  exact ⟨p,hp',by rw [hd,mul_comm p]; rcases h₈ with h|h <;> rw [h] <;> tauto⟩

private theorem seed : ∀ i : Fin 50, 8 ≤ i.val → limit i.val ≤ mult 2 i.val := by
  decide +kernel

theorem odd_floor (he : ¬OddCross N) (hn : 8≤n) (hl : n≤N) :
    limit n ≤ mult 2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n<50
    · exact seed ⟨n,h⟩ hn
    by_contra! h₀
    have h₁ := ih (n-1) (by omega) (by omega) (by omega)
    have h₂ := increasing (show 2*(n-1)<2*n by omega)
    have h₃ : ∀ q z : ℕ, q.Prime → q≠2 → n=q*z → z<8 := by
      intro q z hq hr hz
      by_contra! hs
      have h₄ : z<n := by
        rw [hz]
        simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (show 0<z by omega)
      have h₅ : limit n=limit z := by
        have hh : ¬2∣q := fun h =>
          hr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
        simp only [limit,hz,Nat.prime_two.dvd_mul,hh,false_or]
      rw [h₅,hz] at h₀
      exact he ⟨q,z,hq,hr,hs,by omega,h₀,ih z h₄ hs (by omega)⟩
    by_cases hp : n.Prime
    · have h₄ := prime_multiple hp (by omega)
      have h₅ := mult_lower (show 0<n by omega) 2
      have h₆ := OMA.A211384.prime_increment n (by omega) hp
      have h₇ : n-1≤a (n-1) := increasing.id_le _
      have h₈ := Nat.mul_le_mul_right (a (n-1)) (show 4 ≤ mult 2 (n-1) by
        unfold limit at h₁;split at h₁ <;> omega)
      rw [←mult_eq] at h₈
      have h₉ : mult 2 n=3 := by unfold limit at h₀; split at h₀ <;> omega
      rw [mult_eq 2 n,h₉] at h₂
      omega
    have h₄ : 2∣n := by
      by_contra! ho
      obtain ⟨p,⟨d,hd⟩,hp₁,hp₂⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2≤n)).mp hp
      have hh (x y : ℕ) (hx : x≠1) (hy : n=x*y) : y≤7 := by
        obtain ⟨q,hq,⟨r,hr⟩⟩ := Nat.exists_prime_and_dvd hx
        have hz : n=q*(r*y) := by rw [hy,hr,mul_assoc]
        have hw : q≠2 := fun h' => ho ⟨r*y,by rw [hz,h']⟩
        have hu := h₃ q (r*y) hq hw hz
        have hv := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left (show 0<q*(r*y) by omega))
        have := Nat.le_mul_of_pos_left y hv
        omega
      have hd' : d≠1 := fun h' => by rw [h',mul_one] at hd;omega
      have := Nat.mul_le_mul (hh d p hd' (by rw [mul_comm,hd])) (hh p d (by omega) hd)
      omega
    rw [limit,if_pos h₄] at h₀
    rw [limit,if_neg (by omega : ¬2∣n-1)] at h₁
    have h₅ := Nat.mul_le_mul_right (a (n-1)) h₁
    have h₆ := Nat.mul_le_mul_right (a n) (show mult 2 n≤3 by omega)
    rw [←mult_eq] at h₅ h₆
    have h₇ : 2*a (n-1)<a n := by omega
    have h₈ : a n=M n := by
      have := greedy n (by omega)
      rcases low_multiplier (by omega) (by omega : 3*a (n-1)<2*a n) with hh|hh <;> omega
    obtain ⟨p,hp',hh⟩ := power_or_short (by omega) hp h₃
      (fun k => no_power (by omega) (by omega : 3*a (n-1)<2*a n) 2 k Nat.prime_two)
    have h₉ : 4*a (n/2) ≤ a n := by
      have hx := ih (n/2) (by omega) (by omega) (by omega)
      have hy := Nat.mul_le_mul_right (a (n/2)) (show 4 ≤ mult 2 (n/2) by
        unfold limit at hx; split at hx <;> omega)
      rwa [←mult_eq,show 2*(n/2)=n by omega] at hy
    have h₁₀ : M n ≤ 3*a (n/2) := by
      rcases hh with h'|h'
      · rw [show n/2=p by omega,h']
        exact twice_modulus hp'
      rw [show n/2=2*p by omega,show n=2*(2*p) by omega]
      have hx := cover_pow_prime hp' 1
      rw [show 2^1=2 by decide,show mult 2 2=2 by decide] at hx
      have hy := Nat.le_of_dvd (Nat.mul_pos (by decide) (pos _ (show 0<2*p by omega)))
        (hx.modulus (by omega))
      omega
    have := pos _ (show 0<n/2 by omega)
    omega

theorem only_odd (hn : 7≤n) (hv : mult 2 n=2) : OddCross n := by
  by_contra he
  have h₀ := low_double hn hv
  have h₁ := odd_floor he (by omega) le_rfl
  unfold limit at h₁
  split at h₁ <;> omega

end A211384Tri
#print axioms A211384Tri.odd_floor
#print axioms A211384Tri.only_odd
