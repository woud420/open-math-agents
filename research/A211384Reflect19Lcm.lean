import A211384Reflect19Comparable

/-!
# Amplification at the lcm of the two predecessors

At the large jump let n−1=pq, L=lcm(p−1,q−1), g=gcd(a(p),a(q))
and j=gcd(a(p−1),a(q−1)). If C a(L)≤a(n−2), then 5Cg<4j and
25Cg²<16a(p−1), even when C is large compared with g.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


variable {s t k C H J W A B V : ℕ}

theorem pair_lcm (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) :
    let g := (a p).gcd (a q)
    let j := (a (p-1)).gcd (a (q-1))
    let L := (p-1).lcm (q-1)
    5≤g ∧ g.Coprime j ∧ 5*g*j<4*a (p-1) ∧ 7*j≤a (p-1) ∧ 7*j≤a (q-1) ∧
      a (p-1)*a (q-1)≤j*a L ∧ g*a (n-1)=a p*a q ∧
      a p=a (p-1)+1 ∧ a q=a (q-1)+1 := by
  intro g j L
  have h₀ := (reset_of_jump hn hu h₆ hj).1
  rw [he] at h₀
  have h₁ := Nat.gcd_mul_lcm (a p) (a q)
  rw [←(semi_exact hp hq h₀).1,←he] at h₁
  have h₂ : ¬2∣p*q := fun h => by
    have := (show 3∣a 2 by decide).trans (term_dvd (show 2∣n-1 by omega));omega
  have hp' : 3≤p := by
    have h : ¬2∣p := fun hh => h₂ (dvd_mul_of_dvd_left hh _)
    have := hp.two_le
    omega
  have hq' : 3≤q := by
    have h : ¬2∣q := fun hh => h₂ (dvd_mul_of_dvd_right hh _)
    have := hq.two_le
    omega
  have hx := OMA.A211384.prime_increment _ hp' hp
  have hy := OMA.A211384.prime_increment _ hq' hq
  have h₃ : (a p).Coprime (a (p-1)) := by rw [hx];simp
  have h₄ : g.Coprime j := (h₃.of_dvd_left (Nat.gcd_dvd_left ..)).of_dvd_right
    (Nat.gcd_dvd_left ..)
  obtain ⟨hg,_,_,hk,_,_,_,_,hk'⟩ := all_splits hn hu h₆ hj hp hq he
  obtain ⟨_,_,_,hh,_,_,_,_,hh'⟩ := all_splits hn hu h₆ hj hq hp (by rw [he,mul_comm])
  have h₅ := Nat.le_of_dvd (pos _ (show 0<p-1 by omega)) hk'
  have h₇ := Nat.le_of_dvd (pos _ (show 0<q-1 by omega)) hh'
  rw [Nat.gcd_comm (a (q-1)) (a (p-1))] at h₇
  rw [Nat.gcd_comm (a q) (a p)] at hh
  have h₈ := Nat.mul_lt_mul_of_pos_right hk (Nat.gcd_pos_of_pos_left (a (q-1))
    (pos _ (show 0<p-1 by omega)))
  have h₉ := Nat.le_of_dvd (pos L (Nat.lcm_pos (by omega) (by omega)))
    (Nat.lcm_dvd (term_dvd (Nat.dvd_lcm_left (p-1) (q-1))) (term_dvd (Nat.dvd_lcm_right ..)))
  refine ⟨by unfold g;omega,h₄,?_,
    (Nat.mul_le_mul_right _ (show 7≤(a (p-1)).gcd (a q) by omega)).trans h₅,
    (Nat.mul_le_mul_right _ (show 7≤(a (q-1)).gcd (a p) by omega)).trans h₇,?_,h₁,hx,hy⟩
  · rw [mul_assoc 4] at h₈
    exact h₈.trans_le (Nat.mul_le_mul_left _ h₅)
  rw [←Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul_left _ h₉

theorem large_start (h₀ : 7*J≤X) (h₁ : 11*J≤Y) (hj : 0<J)
    (h₂ : X*Y≤J*A) (h₃ : G*B=(X+1)*(Y+1))
    (hK : K≤4) (h₄ : C*A<K*B) : C*G≤K*J := by
  have h₅ := Nat.mul_lt_mul_of_pos_left h₄ (show 0<J*G by
    have := Nat.pos_of_mul_pos_right (show 0<G*B by rw [h₃];positivity)
    positivity)
  have h₇ : C*G*(X*Y)<K*J*((X+1)*(Y+1)) := by
    apply (Nat.mul_le_mul_left (C*G) h₂).trans_lt
    rw [←h₃]
    nlinarith only [h₅]
  have h₈ : J*(X+Y+1)*4≤X*Y := by
    have ht : 1≤J := hj
    nlinarith only [Nat.mul_le_mul_right X h₁,Nat.mul_le_mul_right Y h₀,
      Nat.mul_le_mul_left J h₀,Nat.mul_le_mul_left J ht]
  by_contra! hh
  have := Nat.mul_le_mul_right (X*Y) (show K*J+1≤C*G by omega)
  nlinarith only [this,h₈,h₇,Nat.mul_le_mul_right (J*(X+Y+1)) hK]


theorem five_four_lcm (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (ho : p≤q)
    (hc : C*a ((p-1).lcm (q-1))≤a (n-2)) :
    let g := (a p).gcd (a q)
    let j := (a (p-1)).gcd (a (q-1))
    5*C*g<4*j ∧ 25*C*g^2<16*a (p-1) := by
  intro g j
  obtain ⟨hg,hc',h₀,h₁,_,h₂,h₃,hx,hy⟩ := pair_lcm hn hu h₆ hj hp hq he
  have h₄ := major hn hu h₆ hj hp hq he ho
  have h₅ := Nat.mul_le_mul_right (a p) (show 25≤5*g by unfold g;omega)
  have h₇ : 11*j≤a (q-1) := by unfold j;unfold g at h₅;omega
  have h₈ := Nat.gcd_pos_of_pos_left (a (q-1)) (pos _ (show 0<p-1 by have := hp.two_le;omega))
  have h₉ := (Nat.mul_le_mul_left 5 hc).trans_lt hj
  rw [←mul_assoc] at h₉
  change g*a (n-1)=a p*a q at h₃
  rw [hx,hy] at h₃
  have h₁₀ := large_start h₁ h₇ h₈ h₂ h₃ (by decide : 4≤4) h₉
  have h₁₁ : 5*C*g<4*j := by
    apply Nat.lt_of_le_of_ne h₁₀
    intro h
    have h₁₂ : g∣4 := hc'.dvd_of_dvd_mul_right (by rw [←h];exact dvd_mul_left ..)
    have := Nat.le_of_dvd (by decide : 0<4) h₁₂
    unfold g at this;omega
  refine ⟨h₁₁,?_⟩
  have h₁₂ := Nat.mul_lt_mul_of_pos_right h₁₁ (show 0<5*g by unfold g;omega)
  change 5*g*j<4*a (p-1) at h₀
  nlinarith only [h₀,h₁₂]

end A211384Reflect19
#print axioms A211384Reflect19.pair_lcm
#print axioms A211384Reflect19.five_four_lcm
