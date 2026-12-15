import A211384ProngPairGrid
import A211384GreedySystem

/-!
# Classification for every prime pair with small half rise

At p=2q−1 with p,q prime and a(p²)=a(p)², suppose the doubling
quotient changes in the half interval and its rise is at most Y.
Then the drop is exactly one, and the two possibilities for the
earlier doubling quotients are K=L=E+2 or K=9E=L+6. Neither
a prime-power assumption on E nor minimality is needed.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem pair_class {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 32≤q) (he : p+1=2*q)
    (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hne : mult 2 (p*(q-1))≠mult 2 (p*(q-1)+(q-1)))
    (hs' : a (p*(q-1)+(q-1))-a (p*(q-1))≤a (p-1)) :
    let j := q-1
    let F := a j
    let E := a q
    let K := mult 2 j
    let L := mult 2 q
    let b := p*j
    let e := b+j
    let u := mult 2 b
    let v := mult 2 e
    u=v+1 ∧
      ((K=E+2 ∧ L=K ∧ u=F+3 ∧ a b=F*a p ∧ a e=(F+1)*a (p-1)) ∨
       (K=9*E ∧ L+6=K ∧ u=3*F+3 ∧ a b=3*F*a p ∧ a e=(3*F+1)*a (p-1))) := by
  intro j F E K L b e u v
  have hj : p-1=2*j := by unfold j;omega
  have hj₀ : 3≤j := by unfold j;omega
  have hF : 32≤F := by
    have h₀ : 32≤q-1 := by
      have h₁ := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
      omega
    exact h₀.trans (increasing.id_le _)
  have hE : E=F+1 := OMA.A211384.prime_increment q (by omega) hq
  obtain ⟨m,hm,hv,hU,hK,hx,hy⟩ := exact_grid hp hj₀ hu hj ha hne hs'
  change v<u at hv
  change u=(u-v)*(m*F+1)+2 at hU
  change K=u*m at hK
  let D := a (p+1)-a p
  obtain ⟨h₀,_,hl,hd,hd',_,_,h₁,h₂,_⟩ := square_data hp hq (by omega) he hu ha
  change E%3=1 at h₀
  change 3∣L at hl
  change 2≤D at hd
  change D≤3*E at hd'
  change L*E+K=K*E+1+D at h₁
  change L*E∣D^2-1 at h₂
  rw [hE] at hd' h₁ h₂
  rw [mul_add K,mul_one] at h₁
  have h₃ : L*(F+1)=K*F+1+D := by omega
  have h₄ : K*F≤9*(F+1)^2 := by
    have h₅ := Nat.le_of_dvd (show 0<D^2-1 by have := Nat.pow_le_pow_left hd 2;omega) h₂
    have h₆ := Nat.pow_le_pow_left hd' 2
    rw [mul_pow] at h₆
    omega
  obtain ⟨α,hα,h⟩ := pair_shape hm (Nat.sub_pos_of_lt hv) hF
    (show K=((u-v)*(m*F+1)+2)*m by rw [←hU,hK]) h₄
  obtain ⟨hL,ha',hb'⟩ := pair_unique hα hF (by omega) hl hd hd' h₃ h₂
    (h.imp (fun h => h.1) (fun h => ⟨h.1,h.2.1⟩))
  change a b=m*F*a p at hx
  change a e=(m*F+1)*a (p-1) at hy
  rcases h with ⟨hK',hh⟩|⟨hK',_,hh⟩
  · have hα' := ha' hK'
    obtain ⟨hm',hz⟩ := hh hα'
    rw [hα',one_mul] at hL hK'
    rw [hm',one_mul] at hx hy
    rw [hm',mul_one] at hK
    exact ⟨by omega,.inl ⟨by omega,by omega,by omega,hx,hy⟩⟩
  have hα' := hb' hK'
  obtain ⟨hm',hz⟩ := hh hα'
  rw [hα'] at hL hK'
  rw [hm'] at hx hy hK
  exact ⟨by omega,.inr ⟨by omega,by omega,by omega,hx,hy⟩⟩

#print axioms pair_class
end A211384Prong
