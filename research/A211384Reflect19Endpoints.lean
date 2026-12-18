import A211384Reflect19Lower

/-!
# Endpoint conditions on the two primes

In the exact case the prime difference is 6 modulo 12.
Without the exact identity, even the lower endpoint q=p+6
requires a jump of ratio above 36/25 at an index t strictly
between p and q. The index t is neither a prime power nor
twice or three times a prime.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}

variable {s t k : ℕ}

theorem edge_band (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1) (hp : p.Prime) (hq : q.Prime) (he : 2*d-1=p*q)
    (ho : p≤q) :
    (q-p)%12=6 ∧ p+6≤q ∧ (q≤2*p → q≤2*p-5) := by
  have h₄ := (reset_factors hd hu hv ha).1
  have h₇ : p*q%24=19 := by omega
  rw [Nat.mul_mod] at h₇
  have hh : ∀ i j : Fin 24, (i.val*j.val)%24=19 → j.val%12=(i.val+6)%12 := by decide
  have h₈ := hh ⟨p%24,Nat.mod_lt _ (by decide)⟩ ⟨q%24,Nat.mod_lt _ (by decide)⟩ h₇
  change (q%24)%12=(p%24+6)%12 at h₈
  exact ⟨by omega,by omega,fun h => (upper_limit hd hu hv ha hp hq he ho h).1⟩

private theorem no_side_power (ht : 1200≤t) (h : LowerJump t)
    (hx : ∀ s : ℕ, t=2*s → 6*a s<a t)
    (r k : ℕ) (hr : r.Prime) : t≠r^k := by
  intro e
  subst t
  cases k with
  | zero => simp at ht
  | succ k =>
    have h₀ := A211384Prong.power_modulus hr k
    have h₁ := h.2.1
    have h₂ := hr.two_le
    have h₃ := pos _ (show 0<r^k by have := hr.pos;positivity)
    have h₄ := Nat.mul_le_mul_right (a (r^k))
      (mult_lower (show 0<r^k by have := hr.pos;positivity) r)
    rw [←mult_eq,←pow_succ'] at h₄
    rcases (show r=2 ∨ r=3 ∨ 4≤r by omega) with rfl|rfl|hh
    · have := hx _ (pow_succ' 2 k)
      omega
    · have h₅ := A211384AP19.six (by rw [pow_succ'] at ht;omega : 155≤3^k)
        (by rw [pow_succ'];omega : 12*3^k≤5*3^(k+1))
      omega
    have := Nat.mul_le_mul_right (a (r^k)) hh
    omega

def Inside (t : ℕ) : Prop :=
  LowerJump t ∧ (∀ r k, Nat.Prime r → t≠r^k) ∧
    ∀ s, t=2*s ∨ t=3*s → ¬s.Prime

theorem lower_inside (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (hl : q=p+6) :
    ∃ t, p<t ∧ t<q ∧ Inside t := by
  have h₀ : ¬2∣n-1 := fun h => by
    have := (show 3∣a 2 by decide).trans (term_dvd h);omega
  have hp' := (large_previous hn hu h₆ hj h₀ hp hq he (by omega)).1
  have h₁ : ¬2∣p := fun h => h₀ (by rw [he];exact dvd_mul_of_dvd_left h q)
  have hg := (all_splits hn hu h₆ hj hp hq he).1
  have h₄ := major hn hu h₆ hj hp hq he (by omega)
  have h₅ := Nat.mul_le_mul_right (a p) (show 25≤5*(a p).gcd (a q) by omega)
  have h₇ := OMA.A211384.prime_increment q (by omega) hq
  rw [show q-1=p+5 by omega] at h₇
  have h₈ : p≤a p := increasing.id_le _
  have h₉ (s : ℕ) (hs : 2*s≤q-1) : 25*a s<4*a p := by
    have h₃ := divisor_growth hn hu h₆ hj hp hq he (show 0<(q-1)/2 by omega)
      (by omega) ⟨2,by omega⟩
    exact (Nat.mul_le_mul (show 25≤5*(a p).gcd (a q) by omega)
      (increasing.monotone (show s≤(q-1)/2 by omega))).trans_lt h₃
  by_contra! h
  have h₁₀ (i : ℕ) (hi : i<5) : 25*a (p+i+1) ≤ 36*a (p+i) ∨
      1 ≤ i ∧ 25*a (p+i+1)<48*a p := by
    by_cases hj' : 25*a (p+i+1) ≤ 36*a (p+i)
    · exact .inl hj'
    have hh := side_jump hn hu h₆ hj hp hq he hl (show p<p+i+1 by omega)
      (by omega) (by rw [Nat.add_sub_cancel];omega)
    have h₁₁ := increasing.monotone (show p≤p+i by omega)
    have h₁₂ := increasing (show p<p+i+1 by omega)
    have h₁₃ := no_side_power (by omega) hh (fun s hs => by
      have := h₉ s (by omega);omega)
    have h₁₄ := h _ (show p<p+i+1 by omega) (by omega)
    unfold Inside at h₁₄
    push Not at h₁₄
    obtain ⟨s,hs,hs'⟩ := h₁₄ hh h₁₃
    have h₁₅ := h₉ s (by omega)
    rcases hs with hs|hs
    · have := hh.2.2.2.1 s hs hs'
      omega
    have := hh.2.2.2.2 s hs hs'
    have h₁₆ : ¬2∣s := fun h => ((Nat.dvd_prime hs').mp h).elim (by omega) (by omega)
    omega
  have h₁₁ := h₁₀ 0 (by decide)
  have h₁₂ := h₁₀ 1 (by decide)
  have h₁₃ := h₁₀ 2 (by decide)
  have h₁₄ := h₁₀ 3 (by decide)
  have h₁₅ := h₁₀ 4 (by decide)
  norm_num [add_assoc] at h₁₁ h₁₂ h₁₃ h₁₄ h₁₅
  omega

end A211384Reflect19
#print axioms A211384Reflect19.edge_band
#print axioms A211384Reflect19.lower_inside
