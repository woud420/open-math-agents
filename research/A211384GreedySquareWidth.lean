import A211384GreedySquared

/-!
# The squared gap at a prime square is bounded by its predecessor term under alignment
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem square_modulus_le {p : ℕ} (hp : p.Prime) (_hp₀ : 3≤p) : M (p^2)≤a p := by
  apply Nat.le_of_dvd (pos _ hp.pos)
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨h₀,h₁⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨e,he,h⟩ := (Nat.dvd_prime_pow hp).mp h₀
  have h₂ : e≤1 := by
    by_contra! hn
    rw [show e=2 by omega] at h
    omega
  exact term_dvd (by rw [h];simpa using pow_dvd_pow p h₂)

theorem prime_square_minimum {p : ℕ} (hp : p.Prime) (hp₀ : 3≤p) :
    a p^2≤a (p^2) := by
  have h₀ := OMA.A211384.prime_increment p hp₀ hp
  have h₁ : (a (p-1)).Coprime (a p) := by rw [h₀];simp
  have h₂ := Nat.le_of_dvd (pos _ (Nat.mul_pos hp.pos (by omega : 0<p-1)))
    (h₁.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_left (p-1) p)) (term_dvd (dvd_mul_right p (p-1))))
  have h₃ := h₂.trans_lt (increasing (show p*(p-1)<p^2 by
    rw [sq];exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos))
  obtain ⟨c,hc⟩ := term_dvd (dvd_pow_self p (by decide : 2≠0))
  rw [hc,mul_comm (a p) c] at h₃
  have h₄ := Nat.lt_of_mul_lt_mul_right h₃
  rw [hc,sq (a p)]
  exact Nat.mul_le_mul_left _ (by omega)

theorem aligned_gap {p n : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hn : Bad n) (hd : p^2∣n) (he : p^2-1∣n-1) :
    let g := a (p^2)-a (p^2-1)
    g<a p ∧ g^2<a (p^2-1) := by
  intro g
  have h₀ := (greedy (p^2) (by nlinarith)).trans (square_modulus_le hp hp₀)
  have h₁ := increasing (show p^2-1<p^2 by have := pow_pos hp.pos 2;omega)
  have h₂ : g<a p := by
    by_contra! h
    have h₃ : a p∣a (p^2) := term_dvd (dvd_pow_self p (by decide))
    have h₄ := Nat.dvd_sub h₃ (dvd_refl (a p))
    rw [show a (p^2)-a p=a (p^2-1) by unfold g at h;omega] at h₄
    have h₅ := h₃.trans (term_dvd hd)
    rw [hn.2.2.2.2] at h₅
    have h₆ := Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (h₄.trans (term_dvd he))).mp h₅)
    exact (show 1<a p from hp.one_lt.trans_le (increasing.id_le p)).ne h₆.symm
  have h₃ := Nat.pow_le_pow_left (show g+1≤a p by omega) 2
  have h₄ := h₃.trans (prime_square_minimum hp hp₀)
  have h₅ : a (p^2)=a (p^2-1)+g := (Nat.add_sub_of_le h₁.le).symm
  exact ⟨h₂,by nlinarith only [h₄,h₅]⟩

#print axioms square_modulus_le
#print axioms prime_square_minimum
#print axioms aligned_gap
end A211384Greedy
