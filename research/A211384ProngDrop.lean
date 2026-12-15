import A211384ProngTail

/-!
# A forced drop after the final prime in a half interval

Let e=(p²−1)/2, b=p(p−1)/2 and v=a(2e)/a(e).  At any bad prime square
with H≢2 mod 3, v is coprime to 3.  If any r in [b,e] has a term not
divisible by 3, either the outer interval is wider than a(e) or a later
drop at n has a(n) ≤ v M(n) and M(2n) ≤ v² M(n).
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem top_dvd {p j : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j) :
    mult 2 (p*j+j)∣a p*scale p+1 := by
  obtain ⟨_,h₁,h₂⟩ := half_indices hp₀ hj
  have h₃ := term_dvd (show p-1∣p*j+j by rw [←h₂];exact dvd_mul_left ..)
  apply Nat.dvd_of_mul_dvd_mul_right (pos _ (by omega : 0<p-1))
  rw [mul_comm (a p*scale p+1) (a (p-1)),←(scale_eq hp (by omega) hu).2,←h₁,mult_eq 2 (p*j+j)]
  exact mul_dvd_mul dvd_rfl h₃

theorem top_mod {p j : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j) (hh : scale p%3≠2) :
    ¬3∣mult 2 (p*j+j) := by
  intro h
  have h₀ := h.trans (top_dvd hp hp₀ hu hj)
  have h₁ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣p-1 by omega))
  rw [OMA.A211384.prime_increment p hp₀ hp,add_mul,one_mul,add_assoc] at h₀
  have := (Nat.dvd_add_right (dvd_mul_of_dvd_left h₁ (scale p))).mp h₀
  omega

theorem drop {p j r : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j) (hh : scale p%3≠2)
    (hr : p*j≤r) (hr' : r≤p*j+j) (ha : ¬3∣a r) :
    let e := p*j+j
    let v := mult 2 e
    a (p*(p-1))+a e<a (p^2-1) ∨
    ∃ n, r<n ∧ n≤e ∧ v<mult 2 (n-1) ∧
      a (n-1)+2≤v*(a n-a (n-1)) ∧
      a (n-1)+2≤v*M n ∧ a n≤v*M n ∧ M (2*n)≤v^2*M n ∧
      (∀ t, n≤t → t≤e → mult 2 t=v ∧ 3∣a t ∧ ¬t.Prime) := by
  intro e v
  obtain ⟨h₀,h₁,_⟩ := half_indices hp₀ hj
  have h₂ : ¬3∣v := top_mod hp hp₀ hu hj hh
  have h₃ : mult 2 r≠v := by
    intro h
    have h' := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 r))
    rw [mult_eq 2 r,h] at h'
    exact ha ((Nat.prime_three.dvd_mul.mp h').resolve_left h₂)
  have h₄ : 3≤r := hp₀.trans ((Nat.le_mul_of_pos_right p (by omega : 0<j)).trans hr)
  rcases tail h₄ hr' rfl h₂ h₃ with h|⟨n,hn,hn',h₅,h₆,h₇,h₈,h₉⟩
  · left
    rw [←h₁,←h₀]
    exact (Nat.add_le_add_right (increasing.monotone (Nat.mul_le_mul_left 2 hr)) _).trans_lt h
  have h₁₀ : M (2*n)∣a (2*n) := by
    unfold M
    apply Finset.lcm_dvd
    exact fun _ hi => term_dvd (Nat.mem_properDivisors.mp hi).1
  have h₁₁ := Nat.le_of_dvd (pos _ (by omega : 0<2*n)) h₁₀
  rw [mult_eq 2 n,(h₉ n le_rfl hn').1] at h₁₁
  refine .inr ⟨n,hn,hn',h₅,h₆,h₇,h₈,?_,h₉⟩
  rw [sq,mul_assoc]
  exact h₁₁.trans (Nat.mul_le_mul_left _ h₈)

#print axioms top_mod
#print axioms drop
end A211384Prong
