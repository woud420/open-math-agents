import A211384GreedyMixedJump

/-!
# Descent by removing a prime factor when the remaining index has a small cofactor
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem Tight.remove {p q x : ℕ} (h : Tight (p*(q*x))) (hp : p.Prime)
    (hq : q.Prime) (hx : 1<x) (hl : x<p) :
    a (q*x)=a (q*x-1)+1 := by
  have h₀ := h.jump hq (dvd_mul_left _ p) hx
  have h₁ := h.gap hp
  have h₂ := increasing.monotone (by omega : x≤p-1)
  have h₃ := increasing (show q*x-1<q*x by have := Nat.mul_pos hq.pos (show 0<x by omega);omega)
  by_contra! h'
  have := Nat.le_of_dvd (show 0<a (q*x)-a (q*x-1)-1 by omega) h₁
  omega

theorem Tight.descend {p q x : ℕ} (h : Tight (p*(q*x))) (hp : p.Prime)
    (hq : q.Prime) (hx : 1<x) (hl : x<p) : Bad (q*x) ∧ Earlier (p*(q*x)) := by
  have hd : q*x∣p*(q*x) := dvd_mul_left _ _
  have h₀ := h.remove hp hq hx hl
  have h₁ := (h.prime hq ((dvd_mul_right q x).trans hd)).1
  have h₂ : q<q*x := by simpa using Nat.mul_lt_mul_of_pos_left hx hq.pos
  have h₃ : ¬(q*x).Prime :=
    fun he => ((Nat.dvd_prime he).mp (dvd_mul_right q x)).elim (by omega) (by omega)
  have h₄ : q*x≠10 := by
    intro he
    have ht : 2∣p*(q*x) := by rw [he];exact dvd_mul_of_dvd_right (by decide) _
    have := (h.prime Nat.prime_two ht).1
    omega
  have h₅ : q*x≠25 := by
    intro he
    have hq' : q∣5 := hq.dvd_of_dvd_pow (n:=2) (by rw [show 5^2=25 by decide,←he];exact dvd_mul_right ..)
    have : q=5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hq').resolve_left (by omega)
    subst q
    have : x=5 := by omega
    subst x
    exact (by decide +kernel : a (5*5)≠a 5*a 5) (h.mul hd)
  have hb : Bad (q*x) := ⟨by omega,h₃,h₄,h₅,h₀⟩
  exact ⟨hb,q*x,by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega : 0<q*x),hb⟩

theorem Tight.triple {p q x : ℕ} (h : Tight (p*(q*x))) (hp : p.Prime)
    (hq : q.Prime) (hx : x.Prime) (hl : x≤p) : Earlier (p*(q*x)) := by
  rcases hl.eq_or_lt with h'|h'
  · subst x
    have hd : p*p∣p*(q*p) := by rw [mul_left_comm];exact dvd_mul_left ..
    have he := h.mul hd
    have hn := prime_exact_large hp he
    have h₀ := square_exact_unit hp (by omega) (by rw [sq,sq];exact he)
    have h₁ : p<p*p := by nlinarith
    have h₂ : 26≤p*p := by nlinarith
    have h₃ : ¬(p*p).Prime :=
      fun h' => ((Nat.dvd_prime h').mp (dvd_mul_right p p)).elim (by omega) (by omega)
    refine ⟨p*p,?_,by omega,h₃,by omega,by omega,by rwa [←sq]⟩
    rw [mul_left_comm]
    simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (by omega : 0<p*p)
  exact (h.descend hp hq hx.one_lt h').2

#print axioms Tight.descend
#print axioms Tight.triple
end A211384Greedy
