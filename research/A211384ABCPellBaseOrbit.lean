import A211384ABCPellStop
import A211384ABCPellBaseDepth
import A211384BoxPellBase

/-!
# The only remaining roots have m ≤ 7

For m ≥ 8 both orientations of the reversed recurrence force
S < mass(ST,XY,1)^145. At m=7 only α=B can escape this bound.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 70000

def ShortOrbit (E K L H P m : ℕ) : Prop :=
  ∃ d A B c α : ℕ, ∃ z : ℕ → ℤ,
    0<d ∧ d≤2 ∧ L=K+d ∧ A=H*d^2 ∧ B=A+d*(H+1) ∧ c=H*d ∧
    ((α=A ∧ m≤6) ∨ (α=B ∧ m≤7)) ∧
    z 0=0 ∧ z 1=(c:ℤ)*α ∧
    (∀ j : ℕ, z (j+2)=(P:ℤ)*z (j+1)-(c:ℤ)^2*z j+((A:ℤ)+B)*(c:ℤ)^(j+2)) ∧
    z m=(A:ℤ)*E*(c:ℤ)^m ∧ z (m-1)=(L:ℤ)*(c:ℤ)^m

theorem base_orbit {E K L H P m X Y S T : ℕ}
    (hh : 2≤H) (hy : 0<Y) (hx : X=Y+1) (hk : Y=K*(E-1))
    (hs : S=X*(Y*H+1)) (ht : T=Y*(X*H+1))
    (hr : StoppingOrbit E K L H P m)
    (hm : 3 ≤ m) (hp : (200*H)^(100*m)<P)
    (ht' : (heightThreshold (1/1000) : ℝ) ≤ A211384ABC.L P) :
    (m ≤ 7 ∧ ShortOrbit E K L H P m) ∨
      S < mass (S*T) (X*Y) 1 ^ 145 := by
  obtain ⟨d,R,A,B,c,α,z,hd,hd',hl,ha,hb,hc,hc₀,ha₀,hab,hb',hα,_,h₀,h₁,hz,hE,hL⟩ := hr
  by_cases h : (α=A ∧ m≤6) ∨ (α=B ∧ m≤7)
  · exact .inl ⟨by omega,d,A,B,c,α,z,hd,hd',hl,ha,hb,hc,h,h₀,h₁,hz,hE,hL⟩
  have he₀ : 0<E := by
    have := Nat.pos_of_mul_pos_left (show 0<K*(E-1) by omega)
    omega
  have hx' : X=K*(E-1)+1 := by omega
  have hi := stopping_identity hx' he₀ hl ha hb hc
  have hc' : c ≤ 2*H := by rw [hc,mul_comm H]; gcongr
  have hp' : (100*c)^(100*m)<P := (Nat.pow_le_pow_left (show 100*c ≤ 200*H by omega) _).trans_lt hp
  have h₂ : (H+1)^100 ≤ P :=
    ((Nat.pow_le_pow_left (by omega : H+1 ≤ 200*H) 100).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 100≤100*m))).trans hp.le
  have hp₁ : 2^100 ≤ P := (Nat.pow_le_pow_left (by omega : 2 ≤ H+1) _).trans h₂
  have hX := orbit_upper hc₀ ha₀ hab hb' hα hm hp' h₀ h₁ hz hE hL hx' (by omega)
  obtain ⟨D,J,F,G,U,N,w,hD,hJ,hF,hG,hU,hN,hw,hwu,hwn,hpl,hfac,_,hpu,_,hg',hf,hD',huw,hf'⟩ :=
    A211384BoxPell.base_factors hc₀ ha₀ hab hb' hα hm hp' h₀ h₁ hz hE hL hi
      (Nat.succ_pos _) hd hd' (by rw [ha,hc]; ring) hb hc hh
  right
  rcases hα with ha' | hb''
  · exact base_depth hx hy hh hs ht hF hJ hD hfac hg' hD' h₂ hU hN hG hpl hw hwu hwn
      huw hpu hp₁ ht' (hf' ha') hX (by omega)
  exact base_depth hx hy hh hs ht hF hJ hD hfac hg' hD' h₂ hU hN hG hpl hw hwu hwn
    huw hpu hp₁ ht' hf hX (by omega)

end A211384ABC

#print axioms A211384ABC.base_orbit
