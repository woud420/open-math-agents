import A211384OddTripleBand

/-!
# A logarithmic bound for the number of losses beyond q=560
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

theorem logs {x y m : ℕ} (hx : 0<x) (hy : 0<y) (hm : x*y≤ m) :
    Nat.log 3 x+Nat.log 3 y≤Nat.log 3 m := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add]
  exact (Nat.mul_le_mul (Nat.pow_log_le_self _ hx.ne')
    (Nat.pow_log_le_self _ hy.ne')).trans hm

theorem Row.medium (h : Row p q r B) (hp : 11≤p) (hq : 560≤q)
    (hx : x.Prime) (ha : 10*p<7*x) (hb : 21*x≤40*p)
    (hl : l=5 ∨ l=7) : Line p q r B (p*l) (x*l) (Nat.log 3 (2*q)) := by
  have hπ : ¬2∣x := fun hh => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hx).mp hh
    omega
  have hₗ : ¬p∣l := fun hh => by
    have := Nat.le_of_dvd (by omega : 0<l) hh
    omega
  have h₀ : p*l<2*(p*q) := by
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (by omega) h.hp.pos
  let u := 2*((q-1+l)/(2*l))+1
  have hu : ¬2∣u ∧ q≤u*l ∧ u*l<q+2*l := by
    rcases hl with rfl|rfl <;> unfold u <;> omega
  obtain ⟨y,hy,hc,hy₁,hy₂⟩ :
      ∃ y, ¬2∣y ∧ ¬x∣y ∧ q≤y*l ∧ y*l<q+28 := by
    by_cases h : x∣u
    · have hn : ¬x∣u+2 := fun h' => by
        have hh := Nat.dvd_sub h' h
        rw [show u+2-u=2 by omega] at hh
        have := Nat.le_of_dvd (by decide : 0<2) hh
        omega
      refine ⟨u+2,by omega,hn,?_,?_⟩ <;> rw [add_mul] <;> omega
    exact ⟨u,hu.1,h,hu.2.1,by omega⟩
  have h₁ : x*y*l<2*(p*q) := by
    rw [mul_assoc]
    have hh := Nat.mul_le_mul hb (show 20*(y*l)<21*q by omega).le
    have hh' := Nat.mul_lt_mul_of_pos_left (show 20*(y*l)<21*q by omega)
      (show 0<40*p by omega)
    nlinarith only [hh',Nat.mul_le_mul_right (20*(y*l)) hb]
  have hm : l*y≤2*q := by rw [mul_comm];omega
  exact (h.prime_line l x y (by omega) hπ hy hₗ hx hc h₀ h₁ hy₁).raise h
    (logs (by omega) (by omega) hm)

theorem Row.above (h : Row p q r B) (hp : 11≤p) (ho : p<q) (hq : 560≤q) :
    Cost p q r B := by
  obtain ⟨x,hx,h₁,h₂⟩ := select hp
  have hl := h.medium hp hq hx h₁ h₂ (.inl rfl)
  have hu := h.medium hp hq hx h₁ h₂ (.inr rfl)
  exact h.overlap hl hu (by omega) (by omega) (by nlinarith only [Nat.mul_le_mul_left p hq,hp])
    (by omega) (by omega) (by omega) (by unfold allowance;omega)

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Row.medium
#print axioms A211384OddTriple.Weighted.Row.above
