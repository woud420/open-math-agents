import A211384BridgeUpperPower

/-!
# Offsets of the next ratio in the exact upper-square case

If V=(H+1)E², K=m(H+1)=E+m+1, the positive divisibility step
W E at p+1 can only have W=K. For W=K±1, cancelling K and H+1
forces W to divide (m+1±1)(m+2±1).
-/

namespace A211384Bridge.UpperPower
open A211384ABC
set_option maxHeartbeats 2200000

variable {H X E F K W m : ℕ}

private theorem offset {n : ℕ} (he : E=F+1) (hf : 0<F)
    (hw : W=E+n) (hn : 0<n) (hn' : n*(n+1)<E)
    (hc : W.Coprime K) (hc' : W.Coprime (H+1))
    (hd : W*E ∣ K*F*((H+1)*E^2)) : False := by
  have h₀ : 0<E := by omega
  have h₁ : W ∣ K*((H+1)*(F*E)) := by
    apply Nat.dvd_of_mul_dvd_mul_right h₀
    convert hd using 1
    ring
  have h₂ := hc'.dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_left h₁)
  have h₃ : W ∣ F*n := by
    apply (Nat.dvd_add_right h₂).mp
    rw [←mul_add,←hw]
    exact dvd_mul_left ..
  have h₄ : W ∣ n*(n+1) := by
    apply (Nat.dvd_add_right h₃).mp
    rw [mul_comm n,←add_mul,show F+(n+1)=W by omega]
    exact dvd_mul_right ..
  have h₅ := Nat.le_of_dvd (Nat.mul_pos hn (show 0<n+1 by omega)) h₄
  omega

theorem next_eq (he : E=F+1) (hf : 0<F)
    (hx : X=K*F+1) (hm : 0 < m) (hmH : E+1=m*H)
    (hK : K=m*(H+1)) (hK' : K=E+m+1)
    (hl : 100000*L 2≤L H) (h₀ : 1<H)
    (hL : 100*L m<51*L H)
    (h₁ : X<W*E) (h₂ : W*E≤X+3*E)
    (hd : W*E ∣ K*F*((H+1)*E^2)) :
    W=K := by
  have h₃ : 16*m<H := by
    by_contra! h
    have h₄ := lmono (show 0<H by omega) h
    rw [lmul (by decide) hm,show L 16=4*L 2 by simpa using lpow 2 4] at h₄
    linarith only [h₄,hL,hl,lpos h₀]
  have h₄ : (m+2)*(m+3)<E := by
    have h₄ := Nat.mul_lt_mul_of_pos_left h₃ hm
    linarith only [h₄,hmH,Nat.le_self_pow (by decide : 2≠0) m,hm]
  have h₅ : X+K=K*E+1 := by rw [hx,he];ring
  have h₆ : K≤W+1 := by
    by_contra! hn
    have h₇ := Nat.mul_le_mul_right E (show W+2≤K by omega)
    rw [add_mul] at h₇
    have h₈ := Nat.le_mul_of_pos_left (m+3) (show 0 < m+2 by omega)
    omega
  have h₇ : W≤K+1 := by
    by_contra! hn
    have h₈ := Nat.mul_le_mul_right E (show K+2≤W by omega)
    rw [add_mul] at h₈
    omega
  have h₈ : H+1 ∣ K := by rw [hK];exact dvd_mul_left ..
  rcases show W=K ∨ W=K+1 ∨ K=W+1 by omega with e|e|e
  · exact e
  · have hc : W.Coprime K := by rw [e,Nat.coprime_self_add_left];exact Nat.coprime_one_left _
    exact (offset (n:=m+2) he hf (by omega) (by omega) h₄ hc (hc.of_dvd_right h₈) hd).elim
  have hc : W.Coprime K := by rw [e,Nat.coprime_self_add_right];exact Nat.coprime_one_right _
  have h₉ := Nat.mul_le_mul (show m≤ m+2 by omega) (show m+1≤ m+3 by omega)
  exact (offset (n:=m) he hf (by omega) hm (h₉.trans_lt h₄) hc (hc.of_dvd_right h₈) hd).elim

#print axioms next_eq

end A211384Bridge.UpperPower
