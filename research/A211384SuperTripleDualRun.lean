import A211384SuperTripleDualSquare

/-!
# Quotients immediately preceding a semiprime fall with gcd four

A first fall below four at pq, with p<q≤2p and gcd(a(p),a(q))=4,
requires a whole interval with quotient four or five. Its left end
is p(p−1), using the coprime terms at consecutive indices p−1 and p.
-/
namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open PairWindow
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {p q n t : ℕ}

theorem even_class (hp : p.Prime) (hl : 5≤p) (he : 2∣a p) : p%12=11 := by
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ : ¬3∣p-1 := by
    intro h
    have := (show 2∣a 3 by decide).trans (term_dvd h)
    omega
  have h₂ : ¬4∣p-1 := by
    intro h
    have := (show 2∣a 4 by decide).trans (term_dvd h)
    omega
  have h₃ : ¬3∣p := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have h₄ := hp.eq_two_or_odd
  have h₅ : (p-1)%4=2 := by omega
  have h₆ : p%3=2 := by omega
  have h₇ : (p%12)%3=2 := by rwa [Nat.mod_mod_of_dvd _ (show 3∣12 by decide)]
  have h₈ : (p%12)%4=3 := by
    rw [Nat.mod_mod_of_dvd _ (show 4∣12 by decide)]
    omega
  have h₉ := Nat.mod_lt p (show 0<12 by decide)
  generalize p%12=x at h₇ h₈ h₉ ⊢
  interval_cases x <;> omega

theorem small_range (hp : p.Prime) (hq : q.Prime) (hl : 5≤p) (ho : p<q)
    (hu : q≤2*p) (hv : Q 2 (p*q)≤3) (hw : Q 2 (p*q)<Q 2 (p*q-1))
    (hg : (a p).gcd (a q)=4) :
    16*a (2*(p*q)) ≤ 81*a p^2 ∧ 81*a p^2 < 96*(a p*a (p-1)) := by
  have h₁ := (Plateau.square (by omega) hq).trans
    (increasing.monotone (show q^2≤2*(p*q) by rw [sq,←mul_assoc];exact Nat.mul_le_mul_right _ hu))
  have h₂ := (semi_cap hp hq hv hw).1
  rw [hg] at h₂
  constructor
  · have hn : 0<2*(p*q) := Nat.mul_pos (by decide) (Nat.mul_pos hp.pos hq.pos)
    apply Nat.le_of_mul_le_mul_right _ (apos hn)
    have hs := Nat.pow_le_pow_left h₂ 2
    rw [mul_pow,mul_pow,mul_pow,←mul_assoc ((3^2:ℕ)^2),sq (a (2*(p*q))),←mul_assoc (4^2)] at hs
    exact hs.trans (Nat.mul_le_mul_left _ h₁)
  have ha := increasing.monotone hl
  rw [show a 5 = 7 by decide] at ha
  have hb := OMA.A211384.prime_increment p (by omega) hp
  rw [sq,mul_left_comm 81,mul_left_comm 96]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (apos hp.pos)

theorem run (hp : p.Prime) (hq : q.Prime) (hl : 5≤p) (ho : p<q)
    (hu : q≤2*p) (hv : Q 2 (p*q)≤3)
    (hprev : ∀ t, 8≤t → t<p*q → 4≤Q 2 t) (hg : (a p).gcd (a q)=4) :
    p%12=11 ∧ q%12=11 ∧ p+12≤q ∧ ∀ t, p*(p-1)≤t → t<p*q →
      (Q 2 t=4 ∨ Q 2 t=5) ∧ 3∣a t ∧ ¬t.Prime := by
  have hp' := even_class hp hl ((by decide : 2∣4).trans (hg ▸ Nat.gcd_dvd_left ..))
  have hq' := even_class hq (by omega) ((by decide : 2∣4).trans (hg ▸ Nat.gcd_dvd_right ..))
  refine ⟨hp',hq',by omega,?_⟩
  have hm := Nat.mul_le_mul hl (show 4≤p-1 by omega)
  have hn := Nat.mul_lt_mul_of_pos_left (show p-1<q by omega) hp.pos
  have hw : Q 2 (p*q)<Q 2 (p*q-1) := by
    have := hprev (p*q-1) (by omega) (by omega)
    omega
  obtain ⟨h₁,h₂⟩ := small_range hp hq hl ho hu hv hw hg
  intro t ht ht'
  have hl' := hprev t (by omega) ht'
  have hu' : Q 2 t<6 := by
    by_contra! h
    have h₃ := Nat.mul_le_mul h (consecutive (by omega) hp (dvd_refl _) ht)
    rw [mul_Q] at h₃
    have h₄ := increasing (show 2*t<2*(p*q) by omega)
    omega
  have h₃ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 t))
  rw [←mul_Q] at h₃
  refine ⟨by omega,(Nat.prime_three.dvd_mul.mp h₃).resolve_left (by omega),?_⟩
  intro h
  have := three_at h (by omega)
  omega

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.run
