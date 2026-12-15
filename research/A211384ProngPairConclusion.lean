import A211384ProngPairRoots
import A211384ProngConstant
import A211384GreedyBand

/-!
# Effective classification and quadratic separation at an exact prime pair

For p=2q−1 with p and q prime, q≥32, suppose p² is bad and a(p²)=a(p)².
On the interval from b=p(q−1) through e=b+q−1, there are four possibilities.
The doubling quotient is constantly two, or the two endpoint quotients differ by
one in one of two explicitly prescribed ways, or the rise Δ satisfies
a(q) a(p−1)² ≤ 73 Δ². The statement uses no prime-power hypothesis on a(q).
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem quad_size {E Y Δ h : ℕ} (hh : 2≤h) (hΔ : (2*h-1)*Y≤2*Δ)
    (hE : E≤41*h^2) : E*Y^2≤73*Δ^2 := by
  have h₀ := Nat.mul_le_mul_right Y (show 3*h≤2*(2*h-1) by omega)
  rw [mul_assoc 2] at h₀
  have h₁ := Nat.pow_le_pow_left (show 3*h*Y≤4*Δ by omega) 2
  have h₂ := Nat.mul_le_mul_right (Y^2) hE
  nlinarith only [h₁,h₂,Nat.zero_le (Δ^2)]

theorem pair_conclusion {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 32≤q) (he : p+1=2*q)
    (hu : Bad (p^2)) (ha : a (p^2)=a p^2) :
    let j := q-1
    let F := a j
    let E := a q
    let Y := a (p-1)
    let K := mult 2 j
    let L := mult 2 q
    let b := p*j
    let e := b+j
    let u := mult 2 b
    let v := mult 2 e
    let Δ := a e-a b
    (2∣K ∧ 2*Δ=Y ∧ ∀ i, b ≤ i → i ≤ e → mult 2 i=2) ∨
      (u=v+1 ∧
        ((K=E+2 ∧ L=K ∧ u=F+3 ∧ a b=F*a p ∧ a e=(F+1)*Y) ∨
         (K=9*E ∧ L+6=K ∧ u=3*F+3 ∧ a b=3*F*a p ∧ a e=(3*F+1)*Y))) ∨
      (Y<Δ ∧ E*Y^2≤73*Δ^2) := by
  intro j F E Y K L b e u v Δ
  have hp₀ : 3≤p := by omega
  by_cases h : u=v
  · left
    have hj : p-1=2*j := by unfold j;omega
    have hw : a (p*(p-1))+a p=a (p^2) := by
      rw [exact_start hp hp₀ ha,ha,OMA.A211384.prime_increment p hp₀ hp]
      ring
    obtain ⟨hd,hv,hΔ,hall⟩ := constant hp hp₀ hu hj hw h
    change v∣K.gcd (scale p+1) at hd
    change 2≤v at hv
    change v*Δ=Y at hΔ
    change ∀ i, b ≤ i → i ≤ e → mult 2 i=v at hall
    rw [one_scale hp hp₀ hu ha] at hd
    have h₀ := Nat.le_of_dvd (show 0<1+1 by decide) (hd.trans (Nat.gcd_dvd_right ..))
    have hv₀ : v=2 := by omega
    rw [hv₀] at hd hΔ hall
    exact ⟨hd.trans (Nat.gcd_dvd_left ..),hΔ,hall⟩
  right
  rcases le_or_gt Δ Y with hΔ|hΔ
  · exact .inl (pair_class hp hq hq₀ he hu ha h hΔ)
  have hlarge : a b+Y<a e := by unfold Δ at hΔ;omega
  obtain ⟨t,ht,ht',ht''⟩ := quad_large hp hq hq₀ he hu ha hlarge
  exact .inr ⟨hΔ,quad_size ht ht' ht''⟩

#print axioms pair_conclusion
end A211384Prong
