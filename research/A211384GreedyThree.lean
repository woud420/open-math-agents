import A211384GreedyGain

/-!
# A factor of three at any multiple of q−1 inside the predecessor
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem three_not_prime_term {q : ℕ} (hq : q.Prime) (hq₀ : 3≤q) :
    ¬3∣a q := by
  obtain ⟨m,hm⟩ := hq.odd_of_ne_two (by omega)
  have h₀ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣q-1 by omega))
  have h₁ := OMA.A211384.prime_increment q hq₀ hq
  omega

theorem prime_multiple {q : ℕ} (hq : q.Prime) (hq₀ : 3≤q) : 3∣mult 2 q := by
  have h := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 q))
  rw [mult_eq] at h
  exact (Nat.prime_three.dvd_mul.mp h).resolve_right (three_not_prime_term hq hq₀)

theorem three_test {p q d : ℕ} (hp : p.Prime) (_hq : q.Prime) (hq₀ : 3≤q) (he : p+1=2*q)
    (hu : Bad (p^2)) (hd : q-1∣d) (hd' : d∣p^2-1)
    (h₃ : 3∣a d/a (q-1)) :
    3∣mult 2 (q-1) ∨ 3∣scale p+1 := by
  have hp₀ : 3≤p := by omega
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
  have h₀ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣p-1 by omega))
  have h₁ := cofactor_test (b:=q-1) (by omega) ⟨2,by omega⟩ hd hd' hp hp₀
    (scale_eq hp hp₀ hu).2 _ h₃ h₀
  have h₂ : a (p-1)/a (q-1)=mult 2 (q-1) := by
    rw [show p-1=2*(q-1) by omega];rfl
  rw [h₂] at h₁
  exact Nat.prime_three.dvd_mul.mp h₁

theorem gain_exact {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 3≤q) (he : p+1=2*q)
    (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hd : q-1∣d) (hd' : d∣p^2-1) (h₃ : 3∣a d/a (q-1)) :
    3∣mult 2 (q-1) ∧ 3∣mult 2 q := by
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ : scale p=1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos (p-1) (by omega)) (pos p hp.pos))
    have h₂ := hu.2.2.2.2
    rw [ha,(scale_eq hp (by omega) hu).2,h₀] at h₂
    rw [h₀]
    nlinarith only [h₂]
  refine ⟨(three_test hp hq hq₀ he hu hd hd' h₃).resolve_right ?_,prime_multiple hq hq₀⟩
  rw [h₁];decide

#print axioms three_test
#print axioms gain_exact
end A211384Greedy
