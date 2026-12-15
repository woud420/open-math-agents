import A211384TriDrop
import A211384EdgeSemiReset

/-!
# The tripling quotient at products of distinct primes
-/

namespace A211384Tri
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Edge A211384Prong
set_option maxHeartbeats 3000000

variable {n N : ℕ}

def ThreeCross (N : ℕ) : Prop := ∃ q z : ℕ, q.Prime ∧ q≠3 ∧ q*z≤N ∧
  (6≤z ∧ mult 3 (q*z)<9 ∧ 9 ≤ mult 3 z ∨
   7≤z ∧ ¬3∣z ∧ mult 3 (q*z)<12 ∧ 12 ≤ mult 3 z)

theorem prime_step (hp : n.Prime) (hn : 7≤n) (h₀ : 9 ≤ mult 3 (n-1)) :
    12 ≤ mult 3 n := by
  by_contra! h
  have ha := OMA.A211384.prime_increment n (by omega) hp
  have hb := increasing (show 3*(n-1)<3*n by omega)
  have hc := increasing.monotone (show 6≤n-1 by omega)
  have hd : a 6=12 := by decide +kernel
  have he := Nat.mul_le_mul_right (a n) (show mult 3 n≤11 by omega)
  rw [←mult_eq] at he
  have hf : mult 3 (n-1)≤11 := by
    by_contra! hf
    have hg := Nat.mul_le_mul_right (a (n-1)) hf
    rw [←mult_eq] at hg
    omega
  have hg : 9 ≤ mult 3 n := by
    by_contra! hg
    have hh := Nat.mul_le_mul_right (a n) (show mult 3 n≤8 by omega)
    have hi := Nat.mul_le_mul_right (a (n-1)) h₀
    rw [←mult_eq] at hh hi
    omega
  have force (i : ℕ) (hi : 9 ≤ mult 3 i) (hl : mult 3 i≤11) : 2∣a i := by
    have hj := (by decide : 4∣a 3).trans (term_dvd (dvd_mul_right 3 i))
    rw [mult_eq 3 i] at hj
    interval_cases mult 3 i <;> omega
  have hh := force n hg (by omega)
  have hi := force (n-1) h₀ hf
  omega

set_option maxRecDepth 48000 in
private theorem base_case : ∀ n : Fin 37, 6≤n.val →
    9 ≤ mult 3 n.val ∧ (¬3∣n.val → 12 ≤ mult 3 n.val) := by
  decide +kernel

theorem nine (he : ¬ThreeCross N) (hn : 6≤n) (hl : n≤N) :
    9 ≤ mult 3 n ∧ (¬3∣n → 12 ≤ mult 3 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hb : n≤36
    · exact base_case ⟨n,by omega⟩ hn
    have h₀ := ih (n-1) (by omega) (by omega) (by omega)
    by_cases hp : n.Prime
    · have h := prime_step hp (by omega) h₀.1
      exact ⟨by omega,fun _ => h⟩
    by_cases ha : ∃ q z, q.Prime ∧ q≠3 ∧ n=q*z ∧ 6≤z
    · obtain ⟨q,z,hq,hr,hz,hz'⟩ := ha
      have hs : z<n := by
        rw [hz]
        simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (show 0<z by omega)
      obtain ⟨h₁,h₂⟩ := ih z hs hz' (by omega)
      rw [hz] at hl ⊢
      constructor
      · by_contra! h
        exact he ⟨q,z,hq,hr,hl,.inl ⟨hz',h,h₁⟩⟩
      intro h
      have h₃ : ¬3∣z := fun h' => h (dvd_mul_of_dvd_right h' _)
      by_contra! h'
      exact he ⟨q,z,hq,hr,hl,.inr ⟨by omega,h₃,h',h₂ h₃⟩⟩
    push Not at ha
    have h₁ : 3∣n := by
      by_contra! h
      obtain ⟨d,⟨v,hv⟩,h₂,h₃⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2≤n)).mp hp
      have h₄ := Nat.pos_of_mul_pos_left (show 0<d*v by omega)
      have h₅ : v≠1 := fun h' => by rw [h',mul_one] at hv;omega
      have hh (i j : ℕ) (hi : i≠1) (hh : n=i*j) : j≤5 := by
        obtain ⟨q,hq,⟨r,hr⟩⟩ := Nat.exists_prime_and_dvd hi
        have hx : n=q*(r*j) := by rw [hh,hr,mul_assoc]
        have hy : q≠3 := fun h' => h ⟨r*j,by rw [hx,h']⟩
        have hz := ha q (r*j) hq hy hx
        have hu := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left (show 0<q*(r*j) by omega))
        have hw := Nat.le_mul_of_pos_left j hu
        omega
      have := Nat.mul_le_mul (hh v d h₅ (by rw [mul_comm,hv])) (hh d v (by omega) hv)
      omega
    refine ⟨?_,fun h => (h h₁).elim⟩
    by_contra! h
    have h₂ := Nat.mul_le_mul_right (a (n-1)) (h₀.2 (by omega))
    have h₃ := Nat.mul_le_mul_right (a n) (show mult 3 n≤8 by omega)
    rw [←mult_eq] at h₂ h₃
    have h₄ := increasing (show 3*(n-1)<3*n by omega)
    have h₅ : 3*a (n-1)<2*a n := by omega
    have h₆ : ∃ q, q.Prime ∧ q∣n ∧ q≠3 := by
      by_contra! h'
      exact no_power (by omega) h₅ 3 _ Nat.prime_three
        (Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (h' _))
    obtain ⟨q,hq,⟨r,hr⟩,hr'⟩ := h₆
    have h₇ := ha q r hq hr' hr
    have h₈ := Nat.pos_of_mul_pos_left (show 0<q*r by omega)
    have h₉ : 3∣r := (Nat.prime_three.dvd_mul.mp (by rw [←hr];exact h₁)).resolve_left
      (fun h => hr' ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm)
    have h₁₀ : n=3*q := by rw [hr,show r=3 by omega,mul_comm]
    have h₁₁ := ih q (by omega) (by omega) (by omega)
    have ha' := Nat.mul_le_mul_right (a q) h₁₁.1
    rw [←mult_eq,←h₁₀] at ha'
    have hb' : M n ≤ 4*a q := by
      rw [h₁₀,←show a 3=4 by decide]
      exact Nat.le_of_dvd (Nat.mul_pos (pos _ (by decide)) (pos _ hq.pos))
        ((semi_upper Nat.prime_three hq).trans (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)))
    rcases low_multiplier (by omega) h₅ with hc|hc <;> have := pos _ hq.pos <;> omega

end A211384Tri
#print axioms A211384Tri.prime_step
#print axioms A211384Tri.nine
