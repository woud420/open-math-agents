import A211384Reflect19Upper
import A211384AP19Verified

/-!
# Forced growth when the predecessor factors are close

At the exact edge, q=p+6, the step at p+2, if prime, is small.
The next three indices therefore include a jump by more than 9/5.
It occurs at 2s or 3s with s composite and not at a prime power.
The five indices p+1 through p+5 always include a jump by more
than 36/25, with greedy multiplier at most three.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


variable {s t k i j : ℕ}

private theorem large_two (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (_ho : p≤q)
    (hh : q≤2*p) (hs : p≤2*s) (hs' : 2*s≤q-1) :
    6< mult 2 s := by
  have h₀ := (all_splits hn hu h₆ hj hp hq he).1
  have h₁ : ¬2∣q := by
    intro h
    have := (show 3∣a 2 by decide).trans (term_dvd
      (show 2∣n-1 by rw [he];exact dvd_mul_of_dvd_right h p))
    omega
  have h₂ := hq.two_le
  have h₃ := divisor_growth hn hu h₆ hj hp hq he (show 0<(q-1)/2 by omega)
    (by omega) ⟨2,by omega⟩
  have h₄ := Nat.mul_le_mul (show 25≤5*(a p).gcd (a q) by omega)
    (increasing.monotone (show s≤(q-1)/2 by omega))
  have h₅ := increasing.monotone hs
  rw [mult_eq 2 s] at h₅
  exact Nat.lt_of_mul_lt_mul_right (show 6*a s < mult 2 s*a s by omega)

private theorem jump_two (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (ho : p≤q)
    (hh : q≤2*p) (hs : p≤2*s) (hs' : 2*s≤q-1)
    (hv : a (2*s)≤2*M (2*s)) : ¬s.Prime := by
  intro h
  have h₀ := large_two hn hu h₆ hj hp hq he ho hh hs hs'
  have h₁ := Nat.le_of_dvd (Nat.mul_pos (pos _ (by decide : 0<2)) (pos _ h.pos))
    ((semi_upper Nat.prime_two h).trans (Nat.lcm_dvd_mul ..))
  rw [show a 2=3 by decide] at h₁
  rw [mult_eq] at hv
  have h₂ := Nat.mul_lt_mul_of_pos_right h₀ (pos _ h.pos)
  omega

private theorem jump_three (hs : 155 ≤ s) (hj : 9*a (3*s-1)<5*a (3*s))
    (hv : a (3*s)≤2*M (3*s)) : ¬s.Prime := by
  intro h
  have h₀ := Nat.le_of_dvd (Nat.mul_pos (pos _ (by decide : 0<3)) (pos _ h.pos))
    ((semi_upper Nat.prime_three h).trans (Nat.lcm_dvd_mul ..))
  rw [show a 3=4 by decide] at h₀
  have h₁ := A211384AP19.six hs (by omega : 12*s≤5*(3*s-1))
  omega

def Outer (k s : ℕ) : Prop := ¬s.Prime ∧ a (k*s)≤2*M (k*s) ∧
  9*a (k*s-1)<5*a (k*s) ∧ (∀ r t, Nat.Prime r → k*s≠r^t)

theorem lower_first (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1) (hp : p.Prime) (hq : q.Prime) (he : 2*d-1=p*q)
    (hl : q=p+6) (ht : (p+2).Prime) :
    Outer 2 ((p+3)/2) ∨ Outer 3 ((p+4)/3) ∨ Outer 2 ((p+5)/2) := by
  obtain ⟨h₀,h₁,h₂,_⟩ := edge_large hd hu hv ha
  have hp' := (semiprime_floor hd hu hv ha hp hq he (by omega)).1
  have h₃ : ¬2∣p := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have h₄ : ¬3∣p := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have h₅ : ¬3∣p+2 := fun h => ((Nat.dvd_prime ht).mp h).elim (by omega) (by omega)
  have h₆ : 3∣p+4 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod]
    rw [Nat.dvd_iff_mod_eq_zero] at h₄ h₅
    rw [Nat.add_mod] at h₅
    have := Nat.mod_lt p (by decide : 0<3)
    interval_cases p%3 <;> norm_num at *
  have h₇ := OMA.A211384.prime_increment _ (show 3≤p+2 by omega) ht
  have h₈ := (unit_growth (by omega) h₀ h₁ h₂ hp hq he (by omega : 2≤p+2) h₇
    (by
      rw [hl] at he
      rw [show p+2-1=p+1 by omega]
      have h : (p+1)*(p+2)<p*(p+6) := by nlinarith
      omega) (by omega)).2
  have h₉ := OMA.A211384.prime_increment q (by omega) hq
  rw [show q-1=p+5 by omega] at h₉
  have heven (s : ℕ) (hs : p≤2*s) (hs' : 2*s≤q-1)
      (hj : 9*a (2*s-1)<5*a (2*s)) : Outer 2 s := by
    have h := A211384Prong.low_multiplier (show 3≤2*s by omega) (by omega)
    have hv' : a (2*s)≤2*M (2*s) := by omega
    exact ⟨jump_two (by omega) h₀ h₁ h₂ hp hq he (by omega) (by omega) hs hs' hv',hv',
      hj,A211384Prong.no_power (by omega) (by omega)⟩
  rcases lt_or_ge (9*a (p+2)) (5*a (p+3)) with hh|hh
  · left;apply heven _ (by omega) (by omega)
    rwa [show 2*((p+3)/2)=p+3 by omega,show p+3-1=p+2 by omega]
  rcases lt_or_ge (9*a (p+4)) (5*a (p+5)) with hh'|hh'
  · right;right;apply heven _ (by omega) (by omega)
    rwa [show 2*((p+5)/2)=p+5 by omega,show p+5-1=p+4 by omega]
  right;left
  let s := (p+4)/3
  have hj : 9*a (3*s-1)<5*a (3*s) := by
    rw [show 3*s=p+4 by unfold s;omega,show p+4-1=p+3 by omega]
    omega
  have hs : 155 ≤ s := by unfold s;omega
  have h := A211384Prong.low_multiplier (show 3≤3*s by omega) (by omega)
  have hv' : a (3*s)≤2*M (3*s) := by omega
  have hn := A211384Prong.no_power (show 8≤3*s by omega) (by omega)
  exact ⟨jump_three hs hj hv',hv',hj,hn⟩


def LowerJump (t : ℕ) : Prop := 36*a (t-1)<25*a t ∧ a t≤3*M t ∧
  ¬t.Prime ∧ (∀ s, t=2*s → s.Prime → a t=9*a s) ∧
  (∀ s, t=3*s → s.Prime → a t=12*a s)

theorem side_jump (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (hl : q=p+6) (ht : p<t) (ht' : t<q) (hx : 36*a (t-1)<25*a t) :
    LowerJump t := by
  have h₀ : ¬2∣n-1 := fun h => by
    have := (show 3∣a 2 by decide).trans (term_dvd h);omega
  have hp' := (large_previous hn hu h₆ hj h₀ hp hq he (by omega)).1
  have h₁ := greedy t (by omega)
  obtain ⟨b,hb⟩ := modulus_dvd (show 3≤t by omega)
  have h₂ : b≤3 := by
    by_contra! h
    have := Nat.mul_le_mul_left (M t) (show 4≤b by omega)
    omega
  have h₃ : a t≤3*M t := by
    rw [hb,mul_comm (M t)]
    exact Nat.mul_le_mul_right _ h₂
  refine ⟨hx,h₃,?_,?_,?_⟩
  · intro h
    have h₄ := OMA.A211384.prime_increment _ (by omega) h
    have h₅ : t-1≤a (t-1) := increasing.id_le _
    omega
  · rintro s rfl hs
    have h₄ := Nat.le_of_dvd (Nat.mul_pos (pos _ (by decide : 0<2)) (pos _ hs.pos))
      ((semi_upper Nat.prime_two hs).trans (Nat.lcm_dvd_mul ..))
    rw [show a 2=3 by decide] at h₄
    have h₅ := large_two hn hu h₆ hj hp hq he (by omega) (by omega) ht.le (by omega)
    have h₇ := Nat.mul_lt_mul_of_pos_right h₅ (pos _ hs.pos)
    rw [←mult_eq] at h₇
    have h₈ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 s))
    have h₉ := odd_prime_mod hs (fun h => ((Nat.dvd_prime hs).mp h).elim (by omega) (by omega))
    have h₁₀ : 3∣mult 2 s := (Nat.prime_three.dvd_mul.mp
      (show 3∣mult 2 s*a s by rwa [←mult_eq])).resolve_right (by omega)
    have h₁₁ := Nat.mul_le_mul_right (a s) (show 9 ≤ mult 2 s by omega)
    rw [←mult_eq] at h₁₁
    omega
  rintro s rfl hs
  have h₄ := Nat.le_of_dvd (Nat.mul_pos (pos _ (by decide : 0<3)) (pos _ hs.pos))
    ((semi_upper Nat.prime_three hs).trans (Nat.lcm_dvd_mul ..))
  rw [show a 3=4 by decide] at h₄
  have h₅ := A211384AP19.six (by omega : 155 ≤ s) (by omega : 12*s≤5*(3*s-1))
  have h₇ : 8*a s<a (3*s) := by omega
  have h₉ : b=3 := by
    by_contra! h
    have := Nat.mul_le_mul_left (M (3*s)) (show b≤2 by omega)
    omega
  rw [h₉] at hb
  obtain ⟨c,hc⟩ : M (3*s)∣4*a s :=
    (semi_upper Nat.prime_three hs).trans (by
      rw [←show a 3=4 by decide];exact Nat.lcm_dvd_mul ..)
  have h₁₀ : c=1 := by
    by_contra! h
    have h₁₁ : 2≤c := by
      have := pos _ hs.pos
      by_contra! h'
      rw [show c=0 by omega,mul_zero] at hc;omega
    have := Nat.mul_le_mul_left (M (3*s)) h₁₁
    omega
  rw [h₁₀,mul_one] at hc
  omega

theorem lower_endpoint (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (hl : q=p+6) :
    ∃ t, p<t ∧ t<q ∧ LowerJump t := by
  have hg := (all_splits hn hu h₆ hj hp hq he).1
  have h₄ := major hn hu h₆ hj hp hq he (by omega)
  have h₅ := Nat.mul_le_mul_right (a p) (show 25≤5*(a p).gcd (a q) by omega)
  have h₇ := OMA.A211384.prime_increment q (by omega) hq
  rw [show q-1=p+5 by omega] at h₇
  have h₈ := (show 40≤a 16 by decide +kernel).trans (increasing.monotone
    (show 16≤p by
      have h : ¬2∣n-1 := fun h => by
        have := (show 3∣a 2 by decide).trans (term_dvd h);omega
      have := (large_previous hn hu h₆ hj h hp hq he (by omega)).1;omega))
  by_contra! h
  have h₉ (i : ℕ) (hi : i<5) : 25*a (p+i+1) ≤ 36*a (p+i) := by
    by_contra! hh
    exact h _ (show p<p+i+1 by omega) (by omega) (side_jump hn hu h₆ hj hp hq he hl
      (by omega) (by omega) (by rwa [Nat.add_sub_cancel]))
  have h₁₀ := h₉ 0 (by decide)
  have h₁₁ := h₉ 1 (by decide)
  have h₁₂ := h₉ 2 (by decide)
  have h₁₃ := h₉ 3 (by decide)
  have h₁₄ := h₉ 4 (by decide)
  norm_num [add_assoc] at h₁₀ h₁₁ h₁₂ h₁₃ h₁₄
  omega

end A211384Reflect19
#print axioms A211384Reflect19.lower_first
#print axioms A211384Reflect19.side_jump
#print axioms A211384Reflect19.lower_endpoint
