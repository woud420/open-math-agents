import A211384GreedyTightLarge

/-!
# A lower bound on the width of terms between two prime factors

If p divides n, h≥p−1 and h,j have a common multiple below n,
then the two integer quotients at that multiple differ by at least one.
The quotient for j is smaller than a(n)/a(p). This supplies a lower
bound on the increase from h to j.
-/
namespace A211384Adjacent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxHeartbeats 1800000

theorem width {p n U h j b : ℕ} (hp : 2≤p) (ha : a n=a p*U)
    (hh : p-1≤h) (hj : h<j) (hb : 0<b) (hl : b<n) (hd : h∣b) (he₀ : j∣b) :
    a (p-1) ≤ (U-1)*(a j-a h) := by
  obtain ⟨e,he⟩ := term_dvd hd
  obtain ⟨f,hf⟩ := term_dvd he₀
  have hf₀ : 0<f := Nat.pos_of_mul_pos_left (by rw [←hf];exact pos _ hb)
  have hf₁ : f<U := by
    have h₀ := Nat.mul_le_mul_right f (increasing.monotone (show p≤j by omega))
    have h₁ := increasing hl
    exact Nat.lt_of_mul_lt_mul_left (show a p*f<a p*U by omega)
  have h₂ := increasing hj
  have h₃ : f<e := Nat.lt_of_mul_lt_mul_left (show a h*f<a h*e by
    rw [←he,hf];exact Nat.mul_lt_mul_of_pos_right h₂ hf₀)
  have h₄ := Nat.mul_le_mul_left (a h) (show f+1≤e by omega)
  rw [mul_add,mul_one] at h₄
  have h₅ : a h ≤ f*(a j-a h) := by
    rw [mul_comm,Nat.sub_mul]
    omega
  exact (increasing.monotone hh).trans
    (h₅.trans (Nat.mul_le_mul_right _ (by omega)))

theorem inside {p n U h j b : ℕ} (hp : 2≤p) (ha : a n=a p*U)
    (hh : p-1≤h) (hj : h<j) (hb : 0<b) (hl : b<n) (hd : h∣b) (he : j∣b)
    {q : ℕ} (hjq : j≤q-1) (ht : p-1<h ∨ j<q-1) (hu : 1<U) :
    a (p-1) < (U-1)*(a (q-1)-a (p-1)) := by
  have h₀ := width hp ha hh hj hb hl hd he
  have h₁ := increasing.monotone hh
  have h₂ := increasing.monotone hjq
  have h₃ := increasing hj
  have h₄ : a j-a h < a (q-1)-a (p-1) := by
    rcases ht with ht|ht <;> have := increasing ht <;> omega
  exact h₀.trans_lt (Nat.mul_lt_mul_of_pos_left h₄ (by omega))

theorem consecutive {p q n U V : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₀ : 3≤p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hc : U=V+1) :
    a (p-1)=(U-1)*(a (q-1)-a (p-1)) := by
  have hw := hu.2.2.2.2
  have hv := increasing (show p-1<q-1 by omega)
  rw [OMA.A211384.prime_increment p hp₀ hp,hc,add_mul,one_mul,mul_add,mul_one] at ha
  rw [OMA.A211384.prime_increment q (by omega) hq,add_mul,one_mul] at hb
  rw [hc,Nat.add_sub_cancel,mul_comm,Nat.sub_mul]
  omega

#print axioms width
#print axioms inside
#print axioms consecutive
end A211384Adjacent
