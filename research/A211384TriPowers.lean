import A211384TriBudget

/-!
# Even drops with one odd prime factor of multiplicity one
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

open A211384Tri

variable {q r m N : ℕ}

theorem cover_pow_prime (hp : q.Prime) (r : ℕ) :
    CofactorCover (2^r*q) (mult 2 (2^r)) := by
  intro p hh hne
  obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hh
  have h₀ := (hpp.dvd_mul.mp hd).resolve_left fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h))
  rw [(Nat.prime_dvd_prime_iff_eq hpp hp).mp h₀,Nat.mul_div_cancel _ hp.pos]

theorem small_pow_prime (hp : q.Prime) (hr : r ≤ 6) (hm : m=2^r*q)
    (hl : 4 ≤ m) (hu : m ≤ 2^128) (hv : mult 2 (2*m)=2)
    (hw : 2 < mult 2 (2*m-1)) : False := by
  have hc : CofactorCover m (mult 2 (2^r)) := hm.symm ▸ cover_pow_prime hp r
  have hb : 0 < mult 2 (2^r) ∧ mult 2 (2^r) ≤ 20 := by
    interval_cases r <;> decide +kernel
  exact (hc.limit hl hb.1 hv hw).2.1 hu |>.not_ge hb.2

theorem small_cover (hc : CofactorCover m 3) (hl : 4 ≤ m) (hn : 4*m ≤ N)
    (he : ¬Earlier N) (hv : mult 2 (2*m)=2) (hw : 2 < mult 2 (2*m-1)) :
    2^128 < m ∧ mult 2 m=6 ∧ M (2*m)=3*a m ∧
      mult 2 (2*m-1)=3 ∧ 3*a m ≤ a (2*m-1) ∧ a (2*m-1) < 4*a m := by
  have ht := half_floor hl hn he hv
  have hu : 2^128 < m := lt_of_not_ge fun h =>
    (hc.limit hl (by decide) hv hw).2.1 h |>.not_ge (by decide)
  rcases hc.ratio hl hv hw with ⟨_,hd⟩|⟨ha,hv',h₁,h₂,hd⟩
  · have := Nat.le_of_dvd (by decide : 0<3) hd
    omega
  have h₀ : mult 2 m=6 := by
    have := Nat.le_of_dvd (by decide : 0<2*3) hd
    by_contra! hh
    rw [show mult 2 m=5 by omega] at hd
    exact (by decide : ¬5∣2*3) hd
  rw [mult_eq 2 m,h₀] at ha
  exact ⟨hu,h₀,by omega,hv',by omega,by omega⟩

theorem eight_prime (hp : q.Prime) (hn : 16*q ≤ N) (he : ¬Earlier N)
    (hv : mult 2 (8*q)=2) (hw : 2 < mult 2 (8*q-1)) :
    2^126 < q ∧ mult 2 (4*q)=6 ∧ M (8*q)=3*a (4*q) ∧
      mult 2 (8*q-1)=3 ∧ 3*a (4*q) ≤ a (8*q-1) ∧ a (8*q-1) < 4*a (4*q) ∧
      ¬18∣a (4*q) := by
  have h₀ := hp.two_le
  have hc := cover_pow_prime hp 2
  rw [show mult 2 (2^2)=3 by decide,show 2^2=4 by decide] at hc
  rw [show 8*q=2*(4*q) by omega] at hv hw
  obtain ⟨hl,h₁,h₂,h₃,h₄,h₅⟩ := small_cover hc (by omega) (by omega) he hv hw
  rw [show 2*(4*q)=8*q by omega] at h₂ h₃ h₄ h₅
  refine ⟨by norm_num at hl ⊢; omega,h₁,h₂,h₃,h₄,h₅,?_⟩
  intro hd
  have hb : M (8*q) ∣ a (4*q) := by
    apply A211384Drop.from_cofactors (by omega)
    intro p hp'
    obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hp'
    rcases hp'.dvd_mul.mp hd' with h|h
    · have h' : p∣2^3 := h
      rw [(Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp (hp'.dvd_of_dvd_pow h'),
        show 8*q/2=4*q by omega]
    rw [(Nat.prime_dvd_prime_iff_eq hp' hp).mp h,Nat.mul_div_cancel _ hp.pos,
      show a 8=18 by decide]
    exact hd
  have := Nat.le_of_dvd (pos _ (show 0<4*q by omega)) hb
  have := pos _ (show 0<4*q by omega)
  omega

end A211384Edge
#print axioms A211384Edge.cover_pow_prime
#print axioms A211384Edge.small_pow_prime
#print axioms A211384Edge.small_cover
#print axioms A211384Edge.eight_prime
