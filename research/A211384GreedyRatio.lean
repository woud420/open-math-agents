import A211384GreedyDenominators

/-!
# Six exact ratios and a short list of gaps
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

def ratios (H S : ℕ) : Prop :=
  H=1 ∧ (S=8 ∨ S=9) ∨ H=2 ∧ (S=6 ∨ S=8) ∨ H=3 ∧ S=6 ∨ H=5 ∧ S=5

theorem ratio {p q : ℕ} (hp : p.Prime) (hq : 3≤q) (he : p+1=2*q)
    (hu : Bad (p^2)) :
    let r := missing (a q) (a (p-1))
    let H := scale p
    let G := a q-a (q-1)
    budget q H r≤a (q-1) →
    G∣12 ∧ G≤6 ∧ ∃ D L : ℕ, 0<D ∧ 0<L ∧ D*L*H=(D+L)*(H+1) ∧
      G∣L ∧ ratios H (D+L) ∧ G^2*a (p-1)=(D+L)*a q*a (q-1) ∧
      G*a (p+1)=G*a (p-1)+D*a q := by
  intro r H G hs
  let c := (a q).gcd (a (q-1))
  obtain ⟨hh',hrc,_,_,_⟩ := absolute hp hq he hu hs
  obtain ⟨hh,hv⟩ := scale_eq hp (by omega) hu
  obtain ⟨hr,hE,_,hcp⟩ := missing_factor hq he hv
  have h₀ := increasing (show q-1<q by omega)
  have hr' : r<a q := ((budget_ge hq hr).trans hs).trans_lt h₀
  obtain ⟨d,t,hd,_,ht,hy,hp',h,h',_⟩ := transfer hp hq he hv hh hr hr' hE hs
  have hc : c∣G := Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have h₃ : c∣a (p-1) := (Nat.gcd_dvd_right ..).trans
    (term_dvd (show q-1∣p-1 from ⟨2,by omega⟩))
  have h₄ : a q∣a (p+1) := term_dvd (by rw [he];exact dvd_mul_left ..)
  have hf : a (q-1)=c*(a (q-1)/c) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  obtain ⟨D,L,hD,hL,h₅,h₆,h₇,h₈,h₉⟩ := denominators hr
    (Nat.gcd_pos_of_pos_left _ (pos _ (by omega))) hd ht (Nat.sub_pos_of_lt h₀)
    hrc hc (hcp.dvd_of_dvd_mul_right h') rfl h₃ hf (Nat.add_sub_of_le h₀.le).symm
    hy hp' h₄ h
  obtain ⟨hg,ht'⟩ := possibilities hD hL hh hh' h₅ h₆ h₇
  exact ⟨hg,(Nat.le_of_dvd hL h₆).trans (denominator hD hL hh h₅),D,L,hD,hL,h₅,h₆,ht',h₈,h₉⟩

theorem ratio_descent {p q : ℕ} (hp : p.Prime) (hq : 26≤q) (he : p+1=2*q)
    (hn : ¬q.Prime) (hu : Bad (p^2)) :
    let r := missing (a q) (a (p-1))
    let H := scale p
    let G := a q-a (q-1)
    budget q H r≤a (q-1) →
    (Earlier (p^2) ∨ ((G=2 ∨ G=3 ∨ G=4 ∨ G=6) ∧
      5*a q*a (q-1)≤G^2*a (p-1) ∧ G^2*a (p-1)≤9*a q*a (q-1))) := by
  intro r H G hs
  obtain ⟨hg,hg',D,L,_,_,_,_,hs',h,_⟩ := ratio hp (by omega) he hu hs
  have h₀ := increasing (show q-1<q by omega)
  have h₁ : 0<G := Nat.sub_pos_of_lt h₀
  by_cases h₂ : G=1
  · have hu' : a q=a (q-1)+1 := by unfold G at h₂;omega
    exact .inl ⟨q,lt_of_lt_of_le (show q<p by omega) (Nat.le_self_pow (by decide) _),
      by omega,hn,by omega,by omega,hu'⟩
  change G≤6 at hg'
  change G∣12 at hg
  have h₃ : G≠5 := fun h => (by decide : ¬5∣12) (h ▸ hg)
  have h₄ : 5≤D+L ∧ D+L≤9 := by unfold ratios at hs';omega
  change G^2*a (p-1)=_ at h
  rw [h]
  exact .inr ⟨by omega, Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₄.1),
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₄.2)⟩

#print axioms ratio_descent
end A211384Greedy
