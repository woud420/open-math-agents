import A211384GreedyPowerMean

/-!
# A power chain above a prime square at every even exponent
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem even_power {p k t : ℕ} (hp : p.Prime) (hp₀ : 6≤p)
    (hk : 1≤k) (hu : Bad (p^(2*(k+1)))) (hm : ¬Earlier (p^(2*(k+1))))
    (ht : 0<t) (hs : (a p-2)*(t^k-1)≤a (p^2-1)) :
    a (p^2)*(a (p^2-1)+t)^k≤a (p^(2*(k+1))) := by
  have h₀ := Nat.pow_sub_one_dvd_pow_sub_one p (dvd_mul_right 2 (k+1))
  have h₁ := pow_dvd_pow p (show 2≤2*(k+1) by omega)
  obtain ⟨_,_,_,h₂,_⟩ := gap_shape hp (by omega) hu h₁ h₀
  have h₃ := OMA.A211384.prime_increment p (by omega) hp
  rw [pow_mul] at hu hm ⊢
  exact power_tail (by nlinarith) (Nat.Prime.not_prime_pow (by decide)) hk hu hm ht
    ((Nat.mul_le_mul_right _ (by omega : a (p^2)-a (p^2-1)≤a p-2)).trans hs)

theorem even_uniform {p k t : ℕ} (hp : p.Prime) (hp₀ : 6≤p)
    (hk : 1≤k) (hu : Bad (p^(2*(k+1)))) (hm : ¬Earlier (p^(2*(k+1))))
    (ht : 0<t) (hs : t^k≤a p+3) :
    a (p^2)*(a (p^2-1)+t)^k≤a (p^(2*(k+1))) := by
  apply even_power hp hp₀ hk hu hm ht
  obtain ⟨l,hl,hg,_,_,_,_,h⟩ := gap_shape hp (by omega) hu
    (pow_dvd_pow p (show 2≤2*(k+1) by omega)) (Nat.pow_sub_one_dvd_pow_sub_one p (dvd_mul_right 2 (k+1)))
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ := Nat.le_mul_of_pos_right (a p) hl
  have h₂ := Nat.mul_le_mul_left (a (p-1)) (show a p+1≤a p*l+(a (p^2)-a (p^2-1)) by omega)
  have h₃ := Nat.mul_le_mul_left (a p-2) (show t^k-1≤a p+2 by omega)
  have h₄ := hp₀.trans (increasing.id_le p)
  have h₅ : a p-2+2=a p := by omega
  nlinarith only [h,h₀,h₂,h₃,h₅]

#print axioms even_power
#print axioms even_uniform
end A211384Greedy
