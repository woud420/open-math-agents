import A211384GreedyPoint

/-!
# The right endpoint forces a prime-free tail
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem post_drop {p b j D X i : ℕ} (hp₀ : 3≤p) (hD : 3≤D) (h₃ : ¬3∣D)
    (hb : 2*b=p*(p-1)) (ht : 2*(b+j)=p^2-1)
    (h₀ : a (p*(p-1))=a (p-1)*X) (h₁ : a (p^2-1)=a (p-1)*(X+1))
    (hu : mult 2 b=D+1) (hv : mult 2 (b+j)=D)
    (h : b < i) (h' : mult 2 i=D) :
    ∀ t, i≤t → t≤b+j → mult 2 t=D ∧ 3∣a t ∧ ¬t.Prime := by
  intro t hit ht'
  have h₂ : a (p-1)<a i := by
    apply increasing
    by_contra! hn
    have h'' : p≤2 := Nat.le_of_mul_le_mul_right (show p*(p-1)≤2*(p-1) by omega) (by omega)
    omega
  have h₄ : a (2*(b+j))=a (2*b)+a (p-1) := by rw [ht,hb,h₀,h₁];ring
  have h₅ : mult 2 t=D := by
    rcases middle_bound hb ht hp₀ h₀ h₁ hu hv hD (h.le.trans hit) ht' with h₅|h₅
    · have h₆ := increasing.monotone (Nat.mul_le_mul_left 2 ht')
      have h₇ := increasing.monotone (Nat.mul_le_mul_left 2 h.le)
      have h₈ := Nat.mul_le_mul_left D (increasing.monotone hit)
      rw [mult_eq 2 i,h'] at h₇
      rw [mult_eq 2 t,h₅.1,add_mul,one_mul] at h₆
      have := increasing.monotone hit
      omega
    exact h₅.1
  have h₆ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 t))
  rw [mult_eq,h₅] at h₆
  have h₇ := (Nat.prime_three.dvd_mul.mp h₆).resolve_left h₃
  have h₈ : p-1<b := by
    by_contra! hn
    have h'' : p≤2 := Nat.le_of_mul_le_mul_right (show p*(p-1)≤2*(p-1) by omega) (by omega)
    omega
  exact ⟨h₅,h₇,fun h' => three_not_prime_term h' (by omega) h₇⟩

#print axioms post_drop
end A211384Greedy
