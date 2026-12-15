import A211384ProngExcluded
import A211384ProngBracket

/-!
# Two crossings at an exact square force a large rise or equal quotients

The test needs only two disjoint crossing intervals for primes above p
and multiples of four. No condition on (p+1)/2 or its term is needed.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem separation {p j t k r i : ℕ} (hp : p.Prime) (hj₀ : 3≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j) (ha : a (p^2)=a p^2)
    (ht : t.Prime) (hpt : p<t)
    (hl : p*(p-1)≤k*t) (hm : k*t<(k+1)*(t-1)) (hk : 4∣k)
    (ht' : r.Prime) (hpr : p<r)
    (hr : (i+1)*(r-1)<p^2) (hm' : i*r<(i+1)*(r-1)) (hi : 4∣i)
    (hsep : (k+1)*(t-1)≤ i*r) :
    let b := p*j
    let e := b+j
    mult 2 b=mult 2 e ∨ 2*a j^2<a e-a b ∨ a (p-1)<a e-a b := by
  intro b e
  by_contra! h
  obtain ⟨hne,hs,hs'⟩ := h
  have hp₀ : 3≤p := by omega
  have h₀ := OMA.A211384.prime_increment p hp₀ hp
  have hw : a (p*(p-1))+a p=a (p^2) := by
    rw [ha,exact_start hp hp₀ ha,h₀];ring
  have hH := one_scale hp hp₀ hu ha
  have h₁ : scale p*(a e-a b)≤2*a j^2 := by rw [hH,one_mul];exact hs
  obtain ⟨hx,hz,hU,hV,hK⟩ := bracket hp hp₀ hu hj hw hne h₁ hs'
  rw [hH,mul_one] at hU hV hK
  have h₂ : mult 2 j=a j+3 := by omega
  have hy : a (p-1)=a j*(a j+3) := by
    rw [hj,mult_eq 2 j,h₂,mul_comm]
  have h₃ : 3∣a j := by
    have h₄ := (by decide : 3∣a 2).trans (term_dvd (show 2∣p-1 by omega))
    rw [hy] at h₄
    rcases Nat.prime_three.dvd_mul.mp h₄ with h|h <;> omega
  have h₄ : a (p*j+j)=a j*((a j+2)^2-1) := by
    rw [hz,hy,show (a j+2)^2=a j^2+4*a j+3+1 by ring,Nat.add_sub_cancel];ring
  exact two_boxes hp hp₀ hu hj ha h₃ (hj₀.trans (increasing.id_le _)) hy hx h₄ (by omega)
    (by omega) ht hpt hl hm hk ht' hpr hr hm' hi hsep

#print axioms separation
end A211384Prong
