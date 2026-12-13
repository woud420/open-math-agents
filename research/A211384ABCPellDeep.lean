import A211384ABCPellStop
import A211384ABCPellSplit
import A211384ABCPellGrowth
import A211384BoxPell

/-!
# The deep half-index stopping roots have large simple-prime mass

Above an effective threshold on P, stopping at any m≥13 forces
the product of the new primes of multiplicity one in ST to exceed
S^(1/123). At m≥21 the lower bound improves to S^(1/21).
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2200000
set_option exponentiation.threshold 70000

theorem split_conversion {P F M X Y H A m k g : ℕ}
    (hp : 1<P) (hx : X=Y+1) (hh : 2≤H) (hh' : H≤P) (ha : A=X*(Y*H+1))
    (hf : P^(m-3) ≤ F^2) (hu : X ≤ P^(2*m+2))
    (he : F^996 < M^1000*P^(4414+100*g))
    (hk : (4*m+5)*1000 < ((m-3)*498-(4414+100*g))*k) :
    A < M^k := by
  have hd : (4414+100*g) ≤ (m-3)*498 := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le,zero_mul] at hk
    omega
  have h₀ : P^((m-3)*498-(4414+100*g)) ≤ M^1000 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0<P) (4414+100*g))
    rw [← pow_add,Nat.sub_add_cancel hd,pow_mul]
    have hi := Nat.pow_le_pow_left hf 498
    rw [← pow_mul F,show 2*498=996 by decide] at hi
    exact hi.trans he.le
  have h₁ : A ≤ P^(4*m+5) := by
    have ht : Y*H+1 ≤ X*H := by rw [hx,add_mul,one_mul]; omega
    rw [ha]
    apply (Nat.mul_le_mul hu (ht.trans (Nat.mul_le_mul hu hh'))).trans
    rw [← pow_succ,← pow_add,show 2*m+2+(2*m+2+1)=4*m+5 by omega]
  apply (Nat.pow_lt_pow_iff_left (by decide : 1000 ≠ 0)).mp
  apply (Nat.pow_le_pow_left h₁ 1000).trans_lt
  rw [← pow_mul,← pow_mul M,mul_comm k 1000,pow_mul M]
  apply (Nat.pow_lt_pow_right hp hk).trans_le
  rw [pow_mul]
  exact Nat.pow_le_pow_left h₀ k

theorem split_orbit {E K L H P m X Y S T k : ℕ}
    (hh : 2≤H) (hy : 0<Y) (hx : X=Y+1) (hk : Y=K*(E-1))
    (hs : S=X*(Y*H+1)) (ht : T=Y*(X*H+1))
    (hr : StoppingOrbit E K L H P m)
    (hm : 13 ≤ m) (hp : (200*H)^(100*m)<P)
    (ht' : (heightThreshold (1/1000) : ℝ) ≤ A211384ABC.L P)
    (hk' : (4*m+5)*1000 < ((m-3)*498-4514)*k) :
    S < mass (S*T) (X*Y) 1 ^ k := by
  obtain ⟨d,R,A,B,c,α,z,hd,hd',hl,ha,hb,hc,hc₀,ha₀,hab,hb',hα,_,h₀,h₁,hz,hE,hL⟩ := hr
  have he₀ : 0<E := by
    have := Nat.pos_of_mul_pos_left (show 0<K*(E-1) by omega)
    omega
  have hx' : X=K*(E-1)+1 := by omega
  have hi := stopping_identity hx' he₀ hl ha hb hc
  have hc' : c ≤ 2*H := by rw [hc,mul_comm H]; gcongr
  have hp' : (100*c)^(100*m)<P := (Nat.pow_le_pow_left (show 100*c ≤ 200*H by omega) _).trans_lt hp
  have h₂ : (H+1)^10 ≤ P :=
    ((Nat.pow_le_pow_left (by omega : H+1 ≤ 200*H) 10).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 10≤100*m))).trans hp.le
  have h₃ : H+1 ≤ P := (Nat.le_self_pow (by decide : 10≠0) (H+1)).trans h₂
  have hp₀ : 1<P := by omega
  obtain ⟨D,J,F,G,U,N,hD,hJ,hF,hG,hU,hN,_,_,hn,_,hpl,hfac,hfz,_,_,hD',hg',w,hw,hwu,hwn,huw,hpu⟩ :=
    A211384BoxPell.factors_small hc₀ ha₀ hab hb' hα (by omega) hp' h₀ h₁ hz hE hL hi
      (Nat.succ_pos _) hd hd' (by rw [ha,hc]; ring) hb hc hh
  obtain ⟨hf,hX⟩ := pell_growth hc₀ ha₀ hab hb' hα (by omega) hp' h₀ h₁ hz hE hL hfz hx' (by omega)
  have h₄ : P*N ≤ G^2 := by
    calc
      _ ≤ P*P^4 := Nat.mul_le_mul_left _ hn
      _ = P^5 := (pow_succ' P 4).symm
      _ ≤ P^(m-3) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ F^2 := hf
      _ ≤ U*F^2 := Nat.le_mul_of_pos_left _ hU
      _ ≤ G^2 := by omega
  have h₅ := lmono (Nat.mul_pos (show 0<P by omega) hN) h₄
  rw [lmul (by omega) hN] at h₅
  have hp₁ : 2^100 ≤ P := ((Nat.pow_le_pow_left (by omega : 2 ≤ 200*H) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega : 100 ≤ 100*m))).trans hp.le
  have h₆ := pell_split hx hy hs ht hF hJ hD hfac (show (F.gcd J)^10 ≤ P^1 by simpa using hg') hD' h₂ hU hN hG hpl hw hwu hwn huw hpu hp₁
    (ht'.trans (le_sub_iff_add_le.mpr h₅))
  exact split_conversion hp₀ hx hh (by omega) hs hf hX h₆ hk'

end A211384ABC
#print axioms A211384ABC.split_orbit
