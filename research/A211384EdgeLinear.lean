import A211384EdgeGlobal
import A211384EdgeDescent
import A211384EdgeFinite

/-!
# Quantified divisibility after removing each proper divisor

For a prime predecessor and any cofactor p of m, each quotient
b=pool(m)/a(2m/p) has to exceed floor((p−1)/4) Q₂(2m/p).
If p≥241 the factor is at least 3 floor((p−1)/4)+2.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop
open A211384Global A211384GreedyTable.Fifth
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000

theorem strong_exchange {m p s : ℕ} (hm : 13≤ m)
    (ha : a (2*m)=2*a (2*m-1)+1) (h : a (m-1)+1<pool m)
    (hp : 2≤p) (he : m=p*s) :
    ∃ b, pool m=a (2*s)*b ∧
      (∀ C : ℕ, Scale (p/4) C → C*mult 2 (2*s)<b) ∧
      (241≤p → (3*(p/4)+2)*mult 2 (2*s)<b) := by
  have hs : 0< s := Nat.pos_of_mul_pos_left (show 0<p*s by omega)
  obtain ⟨b,hb,_,_⟩ := pressure_lower hm ha h p s hp he
  have h₀ : ¬2∣p := fun h => (half_facts hm ha).1 (h.trans (by rw [he];exact dvd_mul_right ..))
  have h₁ : (p/4)*(4*s)≤ m-1 := by
    rw [←mul_assoc,mul_comm _ 4]
    exact Nat.le_sub_one_of_lt (by rw [he];exact Nat.mul_lt_mul_of_pos_right (by omega) hs)
  have h₂ (C : ℕ) (hc : Scale (p/4) C) : C*mult 2 (2*s)<b := by
    have h₃ := (hc (4*s) (by omega)).trans (increasing.monotone h₁)
    apply Nat.lt_of_mul_lt_mul_right
      (show C*mult 2 (2*s)*a (2*s)<b*a (2*s) from ?_)
    rw [mul_assoc,←mult_eq,show 2*(2*s)=4*s by omega,mul_comm b,←hb]
    omega
  exact ⟨b,hb,h₂,fun h₃ => h₂ _ (scaled_linear (by omega))⟩

theorem large_exchange {m : ℕ} (hm : 14≤ m) (hp : (2*m-1).Prime)
    (ha : a (2*m)=2*a (2*m-1)+1) (hM : a (2*m)=M (2*m))
    (hw : mult 2 (2*m-1)=3) (hv : mult 2 (2*m)=2) :
    ∃ p s b, p.Prime ∧ 772<p ∧ m=p*s ∧ 61≤ s ∧
      pool m=a (2*s)*b ∧ b.Coprime 6 ∧
      (3*(p/4)+2)*mult 2 (2*s)<b ∧ p^186<4^186*b^133 := by
  obtain ⟨p,hr,⟨s,hs⟩,hl⟩ := prime_large hm hp ha hM hw hv
  have hs₀ : 0< s := Nat.pos_of_mul_pos_left (show 0<p*s by omega)
  have hs₁ : s≠1 := by
    rintro rfl
    rw [mul_one] at hs
    exact power_pair (i:=1) (j:=1) hm hr hp (by simpa) (pow_one _).symm ha hM
  have hs₂ : 61≤ s := by
    obtain ⟨r,hq,hd⟩ := Nat.exists_prime_and_dvd hs₁
    have hd' := hd.trans (show s∣m by rw [hs];exact dvd_mul_left ..)
    have h₀ := Nat.le_of_dvd hs₀ hd
    by_contra! h
    have h₁ := small_primes ⟨r,by omega⟩ hq (passes_all (by omega) hp ha hw hv hd' (by omega))
    change r∈candidates at h₁
    simp [candidates] at h₁
    omega
  have h₀ := (prime_pressure (by omega) hp ha hM).2.2.2
  obtain ⟨b,hb,_,hg⟩ := strong_exchange (by omega) ha h₀ (by omega : 2≤p) hs
  obtain ⟨b',hb',_,h₂,h₃⟩ := exchange_size (by omega) hp ha hM hw hv (s:=s)
    (Nat.mem_properDivisors.mpr ⟨by rw [hs];exact dvd_mul_left ..,
      by rw [hs];simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hs₀⟩)
  obtain ⟨b'',hb'',_,h₄⟩ := pressure_lower (by omega) ha h₀ p s (by omega) hs
  have hp₀ : 0<a (2*s) := pos _ (by omega)
  rw [show b'=b by exact Nat.eq_of_mul_eq_mul_left hp₀ (hb'.symm.trans hb)] at h₂ h₃
  rw [show b''=b by exact Nat.eq_of_mul_eq_mul_left hp₀ (hb''.symm.trans hb)] at h₄
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr h₂).symm.mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr h₃).symm
  exact ⟨p,s,b,hr,hl,hs,hs₂,hb,hc,hg (by omega),h₄.1⟩

#print axioms strong_exchange
#print axioms large_exchange
end A211384Edge
