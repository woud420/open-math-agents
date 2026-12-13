import A211384WideGridSquare

/-!
# Prime powers forced across the half interval

At an exact arc the odd part of Q·a(n) supported on prime factors
of X−1 agrees with that of a(2n), provided each prime considered
already divides Q·a(n). Thus every prime power in a(2d) over
one of these primes must divide Q·a(n) for each multiple n of d.
The increase in a across all those multiples is correspondingly
larger than the usual a(d) spacing.
-/

namespace A211384Wide
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384BoxUpper
set_option maxHeartbeats 1900000

variable {p j e Q n r d k : ℕ}

theorem Arc.lift (h : Arc p j e Q) (ha : a (p^2)=a p^(2*e))
    (hn : p*j≤n) (hn' : n≤p*j+j) (hr : r.Prime) (hr₂ : r≠2)
    (hrx : ¬r∣a p) (hd : r∣Q*a n) :
    r^k∣Q*a n ↔ r^k∣a (2*n) := by
  obtain ⟨E,hE,_,h₁,h₂⟩ := h n hn hn'
  rw [ha,mul_comm 2 e,pow_mul] at h₂
  have h₃ : 2*a (2*n) = (Q*a n)*(a p^e+E) := by
    nlinarith only [h₂,congrArg (fun z => z*(a p^e+E)) h₁]
  have h₄ : ¬r∣2 := by
    intro h'
    rcases (Nat.dvd_prime Nat.prime_two).mp h' with h'|h'
    · exact hr.ne_one h'
    exact hr₂ h'
  have h₅ : ¬r∣a p^e+E := by
    intro h'
    have h₆ : r∣2*(2*a p^e) := by
      rw [show 2*(2*a p^e)=Q*a n+2*(a p^e+E) by omega]
      exact dvd_add hd (dvd_mul_of_dvd_right h' _)
    have c := hr.coprime_iff_not_dvd.mpr h₄
    exact hrx (hr.dvd_of_dvd_pow (c.dvd_of_dvd_mul_left (c.dvd_of_dvd_mul_left h₆)))
  constructor
  · intro h'
    apply ((hr.coprime_iff_not_dvd.mpr h₄).pow_left k).dvd_of_dvd_mul_left
    rw [h₃]
    exact dvd_mul_of_dvd_left h' _
  intro h'
  apply ((hr.coprime_iff_not_dvd.mpr h₅).pow_left k).dvd_of_dvd_mul_right
  rw [←h₃]
  exact dvd_mul_of_dvd_right h' _

theorem Arc.force (h : Arc p j e Q) (ha : a (p^2)=a p^(2*e))
    (hn : p*j≤n) (hn' : n≤p*j+j) (hr : r.Prime) (hr₂ : r≠2)
    (hrx : ¬r∣a p) (hd : r∣Q*a d) (hd' : d∣n) (hk : r^k∣a (2*d)) :
    (Q*a d).lcm (r^k) ∣ Q*a n :=
  Nat.lcm_dvd (mul_dvd_mul dvd_rfl (term_dvd hd'))
    ((h.lift ha hn hn' hr hr₂ hrx (hd.trans (mul_dvd_mul dvd_rfl (term_dvd hd')))).mpr
      (hk.trans (term_dvd (mul_dvd_mul dvd_rfl hd'))))

theorem Arc.lift_spacing (h : Arc p j e Q) (ha : a (p^2)=a p^(2*e))
    (hQ : 0<Q) (hr : r.Prime) (hr₂ : r≠2) (hrx : ¬r∣a p)
    (hd : r∣Q*a d) (hk : r^k∣a (2*d)) (hd₀ : 0<d)
    {i l : ℕ} (hi : p*j≤d*i) (hl : d*(i+l)≤p*j+j) :
    l*((Q*a d).lcm (r^k)) < 2*a p := by
  let L := (Q*a d).lcm (r^k)
  have h₀ (s : ℕ) (hs : s≤l) : p*j≤d*(i+s) ∧ d*(i+s)≤p*j+j := by
    exact ⟨hi.trans (Nat.mul_le_mul_left d (by omega)),(Nat.mul_le_mul_left d (by omega)).trans hl⟩
  have h₁ (s : ℕ) (hs : s≤l) : L∣Q*a (d*(i+s)) :=
    h.force ha (h₀ s hs).1 (h₀ s hs).2 hr hr₂ hrx hd (dvd_mul_right ..) hk
  have h₂ (s : ℕ) (hs : s≤l) :
      Q*a (d*i)+s*L≤Q*a (d*(i+s)) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have h₃ := SuperGrowth.increasing
        (Nat.mul_lt_mul_of_pos_left (show i+s < i+s.succ by omega) hd₀)
      have h₄ := Nat.mul_lt_mul_of_pos_left h₃ hQ
      have h₅ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₄)
        (Nat.dvd_sub (h₁ s.succ hs) (h₁ s (by omega)))
      have := ih (by omega)
      rw [Nat.succ_mul,←add_assoc]
      exact (Nat.add_le_add_right this _).trans (by
        rw [add_comm];exact (Nat.le_sub_iff_add_le h₄.le).mp h₅)
  obtain ⟨E,_,hE,h₃,_⟩ := h (d*i) hi (by
    have h₄ := (h₀ 0 (by omega)).2
    simpa using h₄)
  obtain ⟨F,hF,_,h₄,_⟩ := h (d*(i+l)) (h₀ l le_rfl).1 hl
  have h₅ := h₂ l le_rfl
  change l*L<2*a p
  omega

#print axioms Arc.lift
#print axioms Arc.lift_spacing
end A211384Wide
