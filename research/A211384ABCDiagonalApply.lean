import A211384ABCDiagonalBox
import A211384BridgeHalf
import A211384ABCDiagonal

/-!
# Repetition inside the upper term on the diagonal
-/

namespace A211384Bridge
open A211384ABC OAI.NumberTheory.ABC Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 3700000
set_option exponentiation.threshold 10000000000000

namespace Diagonal
variable {H X Y N D Q f E F K : ℕ}

theorem obstruct_general {G : ℕ}
    (hn : 100≤N) (hn' : N^100000000≤H)
    (hxl : H^3≤N*X) (hxu : X≤N*H^3)
    (hd : 0<D) (hd' : D≤N) (hq : 0<Q) (hq' : Q≤N)
    (ht : D*(X*H+1)=(H+1)*Q*f^6)
    (he : E=F+G) (hG : 0<G) (hG₀ : G≤N) (hx : X=K*F+1) (hk : 0<K) (hke : K*G≤N*E)
    (hev : E ∣ G*(X*H+1)) (hdiv : H-1 ∣ D*X)
    (hl : E^99999999 ≤ (radical E)^100000000) :
    False := by
  have hh : 1<H := lt_of_lt_of_le (show 1<N by omega)
    ((Nat.le_self_pow (by decide) N).trans hn')
  obtain ⟨g,r,s,j,hg,hr,hs,hj,her,hks,hhj,hrd⟩ := Diagonal.split he hk hx hG hev ht
  have hs' : s≤N^2*r := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [←hks,mul_left_comm g,←her,sq,mul_assoc N]
    exact Nat.mul_le_mul hG₀ hke
  have hf : 0<f := by
    by_contra! h
    simp [show f=0 by omega] at ht
    omega
  obtain ⟨hj',h₀,h₁,h₂,h₃,h₄,h₅⟩ :=
    bounds hn hn' hxl hxu hd' hq hq' hf ht he hG hG₀ hx hk hke hh hg hr hj her hhj hrd hl
  obtain ⟨z,hz,hz',hz₀⟩ := small_quotient hx he hh her hks hhj hg hj' hd hdiv hj
  let m := G*Q*f/radical r
  let b := G*Q*(r/radical r)
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hG hq) hf) hrd) (rad_pos hr)
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos hG hq) (Nat.div_pos (Nat.le_of_dvd hr (rad_dvd r)) (rad_pos hr))
  obtain ⟨n,hn₀,hr₀,hj₀,hz₁,hd₀,hM,hB,hs₀⟩ :=
    box hn hh hd hd' hq hq' hr hs' hj hj' hz hz₀ hm hb h₀ h₁ h₂ h₃ h₄ h₅
  apply exclude_general (M:=z^2*j^2*Q*m^6) (B:=D*b^6) hn₀ hr hr₀ hs hs₀ hj hj₀ hz hz₁ hd hd₀
    (by positivity) hM (by positivity) hB
  have hi : j^2*X+(H+1)*s*j = (H+1)^2*s*r+j^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg hg)
    rw [hx]
    linear_combination (g*j+(H+1)*G)*K*F*hhj.symm+
      (H+1)*g*s*hhj.symm+(H+1)^2*F*hks+(H+1)^2*g*s*(her-he)
  apply equation hi hj' hh hz' ht
  apply Nat.eq_of_mul_eq_mul_right (rad_pos hr)
  unfold m b
  rw [mul_right_comm _ f,mul_assoc (G*Q),Nat.div_mul_cancel (rad_dvd r),
    mul_right_comm (G*Q*f/radical r) r,Nat.div_mul_cancel hrd]
  ring

theorem obstruct
    (hn : 100≤N) (hn' : N^100000000≤H)
    (hxl : H^3≤N*X) (hxu : X≤N*H^3)
    (hd : 0<D) (hd' : D≤N) (hq : 0<Q) (hq' : Q≤N)
    (ht : D*(X*H+1)=(H+1)*Q*f^6)
    (he : E=F+1) (hx : X=K*F+1) (hk : 0<K) (hke : K≤4*E)
    (hev : E ∣ X*H+1) (hdiv : H-1 ∣ D*X)
    (hl : E^99999999 ≤ (radical E)^100000000) :
    False := by
  apply obstruct_general hn hn' hxl hxu hd hd' hq hq' ht he (by decide) (by omega) hx hk _ _ hdiv hl
  · rw [mul_one]
    exact hke.trans (Nat.mul_le_mul_right _ (by omega))
  · simpa using hev

end Diagonal

theorem diagonal_repeated :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, q.Prime → p+1=2*q → a (p-1)/a (q-1)=a (p+1)/a q →
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 10000000000000 ∨
      (radical (a q))^100000000 < (a q)^99999999 := by
  filter_upwards [uniform_scale,eventually_ge_atTop 20] with p h hp₀ hp hu q hq hpq hw
  let K := a (p-1)/a (q-1)
  let X := a p
  let Y := a (p-1)
  let H := (a (p^2)-X)/(X*Y)
  rcases h hp hu with hm|⟨N,D,Q,f,I,c,hn,hn',_,_,_,hx,_,hb,hxl,hxu,hd,hd',hq₀,hq',_,ht,_,hi⟩
  · exact .inl hm
  have he := OMA.A211384.prime_increment q (by omega) hq
  have hk : a (p-1)=K*a (q-1) := by
    have h₂ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
    rw [mul_comm K,Nat.mul_div_cancel' h₂]
  have hkp : 0<K := Nat.pos_of_mul_pos_right (show 0<K*a (q-1) from hk ▸ pos _ (by omega))
  have hw' : a (p+1)=K*a q := by
    unfold K
    rw [hw,Nat.div_mul_cancel (term_dvd (show q ∣ p+1 by rw [hpq];exact dvd_mul_left ..))]
  have hx' : a p=K*a (q-1)+1 := by rw [hx,hk]
  have hke : K≤4*a q := by
    have h₀ : a (p+1)≤a p+3*a q := by
      apply le_trans _ (Nat.add_le_add_left (half_pair_modulus hq) (a p))
      rw [←hpq,recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have h₁ : a (p+1)=a (p-1)+K := by rw [hw',he,mul_add,mul_one,hk]
    have h₂ := pos q hq.pos
    omega
  have hev : a q ∣ a p*H+1 := by
    have h₀ := term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
    change a (p^2-1)=a (p-1)*(a p*H+1) at hb
    rw [hw',hb,hk,mul_assoc] at h₀
    have h₁ : (a q).Coprime (a (q-1)) := by
      rw [he,Nat.coprime_self_add_left]
      exact Nat.coprime_one_left _
    exact h₁.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hkp h₀)
  have hdiv : H-1 ∣ D*a p := by
    have h₀ : H-1 ∣ D*(a (p-1)*H+1) := by
      change D*(a (p-1)*H+1)=(H-1)*I*c^6 at hi
      rw [hi,mul_assoc]
      exact dvd_mul_right ..
    have hh : 1<H := lt_of_lt_of_le (show 1<N by omega)
      ((Nat.le_self_pow (by decide) N).trans hn')
    have h₁ : D*(a (p-1)*H+1)=(H-1)*(D*a (p-1))+D*a p := by
      rw [hx]
      have h₂ : H-1+1=H := by omega
      linear_combination D*a (p-1)*h₂.symm
    rw [h₁] at h₀
    exact (Nat.dvd_add_right (dvd_mul_right ..)).mp h₀
  right
  by_contra! hl
  exact Diagonal.obstruct hn hn' hxl hxu hd hd' hq₀ hq' ht he hx' hkp hke hev hdiv hl

#print axioms diagonal_repeated
end A211384Bridge
