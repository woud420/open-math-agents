import A211384GreedyShared

/-!
# A unit step at the first factor forces one at the second

Suppose n = kp, n−1 = (k−1)q and the quotients K = a(n)/a(p),
V = a(n−1)/a(q) are consecutive. Write Y = a(p−1), R = a(q−1)
and F = a(q)−a(p). If p gives a unit step then Y = VF and R ≤ Y+F.
Writing a(n−k) = LY = UR, monotonicity gives U < L ≤ V+1.
It follows that Y ≤ U(R−Y) ≤ VF = Y. Thus q gives a unit step,
without any hypothesis on the rounding moduli or the preceding jumps.
-/

namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 1400000

private theorem transfer_arith {Y R F U V L : ℕ}
    (hf : 0<F) (hu : 0<U) (hr : R≤Y+F) (hy : Y=V*F)
    (hc : L*Y=U*R) (hla : U<L) (hlb : L*Y<(V+1)*Y+V) :
    R=Y+F ∧ U=V ∧ L=V+1 := by
  have hv := Nat.le_mul_of_pos_right V hf
  have h₀ : L≤V+1 := by
    by_contra! hh
    have h := Nat.mul_le_mul_right Y hh
    rw [Nat.succ_mul] at h
    omega
  have h₁ := Nat.mul_le_mul_right Y hla
  rw [Nat.succ_mul,hc] at h₁
  have h₂ := Nat.mul_le_mul_left U hr
  rw [mul_add] at h₂
  have h₃ : V≤U := Nat.le_of_mul_le_mul_right (by omega : V*F≤U*F) hf
  have h₄ : R=Y+F := by
    apply Nat.eq_of_mul_eq_mul_left hu
    rw [mul_add,show U=V by omega]
    rw [show U=V by omega] at h₁ h₂
    omega
  exact ⟨h₄,by omega,by omega⟩

theorem consecutive_transfer {p q k : ℕ} (hk : 2≤k) (hp : 3≤p)
    (he : k*p-1=(k-1)*q) (hu : Bad (k*p))
    (hm : mult k p=mult (k-1) q+1) (hs : a p=a (p-1)+1) :
    a q=a (q-1)+1 ∧ mult (k-1) (q-1)=mult (k-1) q ∧
      mult k (p-1)=mult k p ∧
      a (k*p)-a (k*p-k)=mult k p := by
  let V := mult (k-1) q
  let U := mult (k-1) (q-1)
  let L := mult k (p-1)
  let F := a q-a p
  let Y := a (p-1)
  let R := a (q-1)
  obtain ⟨hpq,h₀,h₁⟩ := factor_indices hk (by omega) he
  have hf := increasing hpq
  have hq := increasing (show q-1<q by omega)
  have hu₀ : 0<U := (show 0<k-1 by omega).trans_le (mult_lower (by omega) _)
  have h₂ : a (k*p)=(V+1)*(Y+1) := by rw [mult_eq,hm,hs]
  have h₃ : a (k*p-1)=V*(Y+1+F) := by
    have ha : Y+1+F=a q := by unfold Y F;omega
    rw [ha,he,mult_eq]
  have h₄ : Y=V*F := by
    rw [add_mul,one_mul] at h₂
    rw [mul_add V (Y+1)] at h₃
    have := hu.2.2.2.2
    omega
  have h₅ : a (left k p)=L*Y := mult_eq ..
  have h₆ : L*Y=U*R := by rw [←h₅,h₀];exact mult_eq ..
  have h₇ := (shared_terms hk hp he hu).1
  have h₈ := increasing (show left k p<k*p-1 by omega)
  have h₉ : L*Y<(V+1)*Y+V := by
    rw [mul_add,mul_one] at h₂
    have := hu.2.2.2.2
    omega
  obtain ⟨h₁₀,h₁₁,h₁₂⟩ := transfer_arith
    (by unfold F;omega : 0<F) hu₀ (by unfold R Y F;omega : R≤Y+F) h₄ h₆ h₇ h₉
  rw [mul_add,mul_one] at h₂
  rw [h₁₂] at h₅
  rw [show k*p-k=left k p by omega]
  refine ⟨?_,h₁₁,h₁₂.trans hm.symm,?_⟩
  · unfold R Y F at h₁₀
    omega
  rw [hm]
  change _ = V+1
  omega

theorem consecutive_descent {p q k : ℕ} (hk : 2≤k) (hp : 3≤p)
    (he : k*p-1=(k-1)*q) (hu : Bad (k*p))
    (hm : mult k p=mult (k-1) q+1) (hs : a p=a (p-1)+1)
    (hq : 26≤q) (hc : ¬q.Prime) : Bad q ∧ Earlier (k*p) := by
  have hb : Bad q := ⟨by omega,hc,by omega,by omega,
    (consecutive_transfer hk hp he hu hm hs).1⟩
  have hl := Nat.le_mul_of_pos_left q (by omega : 0<k-1)
  exact ⟨hb,q,by omega,hb⟩

end A211384Greedy

#print axioms A211384Greedy.consecutive_transfer
#print axioms A211384Greedy.consecutive_descent
