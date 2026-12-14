import A211384GreedyAligned

/-!
# The quotient identity forces the original index to be the prime square

The alignment gives (p²−1) | 2(n/p−p). In the next residue class,
three doublings of p(p−1) already cost more than the permitted term.
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem residue_index {n p : ℕ} (hp : 19≤p) (hn : p<n)
    (hd : p∣n) (hm : p-1∣n-1) (hp' : p+1∣n-1) :
    n=p^2 ∨ 8*(p*(p-1))≤n := by
  obtain ⟨m,rfl⟩ := hd
  have h₀ : 1<m := Nat.lt_of_mul_lt_mul_left (show p*1<p*m by omega)
  have h₁ : p-1∣m-1 := by
    have h := Nat.dvd_sub hm (dvd_mul_right (p-1) m)
    rwa [show p*m-1-(p-1)*m=m-1 by rw [Nat.sub_mul,one_mul];have : m≤p*m := Nat.le_mul_of_pos_left _ (by omega);omega] at h
  have h₂ : p≤m := by have := Nat.le_of_dvd (by omega : 0<m-1) h₁;omega
  have h₃ : p-1∣m-p := by
    have h := Nat.dvd_sub h₁ (dvd_refl (p-1))
    rwa [show m-1-(p-1)=m-p by omega] at h
  have h₄ : p+1∣m-p := by
    have h := Nat.dvd_sub (dvd_mul_right (p+1) m) hp'
    rw [show (p+1)*m-(p*m-1)=m+1 by rw [add_mul,one_mul];omega] at h
    have h' := Nat.dvd_sub h (dvd_refl (p+1))
    rwa [show m+1-(p+1)=m-p by omega] at h'
  have h₅ : (p-1).gcd (p+1)∣2 := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_right (p-1) (p+1)) (Nat.gcd_dvd_left ..)
    rwa [show p+1-(p-1)=2 by omega] at h
  have h₆ := Nat.mul_dvd_mul h₅ (Nat.lcm_dvd h₃ h₄)
  rw [Nat.gcd_mul_lcm] at h₆
  rcases h₂.eq_or_lt with h|h
  · left;rw [h,pow_two]
  have h₇ := Nat.le_of_dvd (by omega : 0<2*(m-p)) h₆
  have h₈ : 8*(p-1)≤m := by
    zify [h.le,show 1≤p by omega] at h₇ ⊢
    nlinarith
  right
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left p h₈

theorem twice {k : ℕ} (hk : 0<k) : 2*a k≤a (2*k) := by
  obtain ⟨b,hb⟩ := term_dvd (dvd_mul_left k 2)
  have h := increasing (show k<2*k by omega)
  have h₀ : 1<b := Nat.lt_of_mul_lt_mul_left (show a k*1<a k*b by omega)
  rw [hb,mul_comm]
  exact Nat.mul_le_mul_left _ h₀

theorem location {n p : ℕ} (hu : Bad n) (hp : p.Prime) (h₃ : 19≤p)
    (hn : p<n) (hd : p∣n) (hm : p-1∣n-1) (hp' : p+1∣n-1)
    (hs : height n p≤5) : n=p^2 := by
  rcases residue_index h₃ hn hd hm hp' with h|h
  · exact h
  have he := OMA.A211384.prime_increment p (by omega) hp
  obtain ⟨_,hv⟩ := aligned_height hu hp (by omega) hn hd hm
  let k := p*(p-1)
  have hk : 0<k := Nat.mul_pos hp.pos (by omega)
  have hc : (a p).Coprime (a (p-1)) := by rw [he];simp
  have h₀ := Nat.le_of_dvd (pos k hk) (hc.mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  have h₁ := twice hk
  have h₂ := twice (show 0<2*k by omega)
  have h₄ := twice (show 0<2*(2*k) by omega)
  have h₅ := increasing.monotone h
  change a (8*k)≤a n at h₅
  rw [show 8*k=2*(2*(2*k)) by ring] at h₅
  have h₆ := hu.2.2.2.2
  rw [hv] at h₆
  have h₇ := Nat.mul_le_mul_left (a (p-1)) (Nat.mul_le_mul_left (a p) hs)
  have h₈ := pos (p-1) (by omega)
  have h₉ := Nat.le_mul_of_pos_left (a (p-1)) (pos p hp.pos)
  exfalso
  nlinarith only [h₀,h₁,h₂,h₄,h₅,h₆,h₇,h₈,h₉]

#print axioms location
end A211384Greedy
