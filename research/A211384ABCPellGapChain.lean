import A211384ABCPellGap

/-!
# The half-index dichotomy without primality of q

The same integer descent applies to E=F+G for G>0. The descent
stops at a root or gives E^(n+1)<(HG²)^(n+1)K^(n+2). This includes
the case L<K, for then E<KG follows from the order of the terms.
-/

namespace A211384ABC
open A211384BoxHalf

set_option maxHeartbeats 2200000

def GapOrbit (E G K L H P m : ℕ) : Prop :=
  ∃ d R A B c α : ℕ, ∃ z : ℕ → ℤ,
    0<d ∧ L=K+d ∧ A=H*G*d^2 ∧ B=A+d*(H+1) ∧ c=H*G*d ∧
    (α=A ∨ α=B) ∧ P*L+A+B=H*d^2*E+R ∧
    z 0=0 ∧ z 1=(c:ℤ)*α ∧
    (∀ j : ℕ, z (j+2)=(P:ℤ)*z (j+1)-(c:ℤ)^2*z j+((A:ℤ)+B)*(c:ℤ)^(j+2)) ∧
    z m=(H:ℤ)*d^2*E*(c:ℤ)^m ∧ z (m-1)=(L:ℤ)*(c:ℤ)^m

private theorem gap_large {E G H K L R n : ℕ}
    (hk : 2 ≤ K) (hg : 0<G)
    (hR : E*R+G*K*(H+1)=H*G^2*K^2) (hl : K ≤ L)
    (h : L^n ≤ R^(n+1)) :
    E^(n+1)<(H*G^2)^(n+1)*K^(n+2) := by
  have hp : 0 < G*K*(H+1) := Nat.mul_pos (by positivity) (Nat.succ_pos _)
  apply Nat.lt_of_mul_lt_mul_right (a:=K^n)
  calc
    _ ≤ E^(n+1)*R^(n+1) :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hl n).trans h)
    _ = (E*R)^(n+1) := (mul_pow ..).symm
    _ < (H*G^2*K^2)^(n+1) := Nat.pow_lt_pow_left (by omega) (by omega)
    _ = _ := by rw [mul_pow,← pow_mul,mul_assoc,← pow_add,show 2*(n+1)=n+2+n by omega]

theorem gap_descent {E F G X K L H n : ℕ} (he : E=F+G) (hx : X=K*F+1)
    (hg : 0<G) (hk : 2≤K) (hh : 2≤H) (hl : X<L*E)
    (hdiv : L*E ∣ K*F*(X*H+1))
    (hsize : (H*G^2)^(n+1)*K^(n+2) ≤ E^(n+1)) :
    let d := L-K
    let A := H*G*d^2
    let B := A+d*(H+1)
    let c := H*G*d
    ∃ P : ℤ, 0<d ∧ E ≤ (P.toNat*(d+1)+A+B)*K ∧
      (P ≤ (1+(c:ℤ)^2)*(B*(c+1)^n)^2 ∨
        ∃ m : ℕ, 3 ≤ m ∧ m≤n+2 ∧ GapOrbit E G K L H P.toNat m) := by
  intro d A B c
  have hKG : K*G < E := by
    by_contra! h
    have h₀ : G≤H*G^2 := by
      apply (Nat.le_self_pow (by decide : 2≠0) G).trans
      exact Nat.le_mul_of_pos_left _ (by omega)
    have h₁ := Nat.pow_le_pow_left (h.trans (Nat.mul_le_mul_left K h₀)) (n+1)
    rw [mul_comm K,mul_pow] at h₁
    exact (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega : 1<K)
      (Nat.lt_succ_self (n+1))) (by positivity : 0<(H*G^2)^(n+1))).not_ge (hsize.trans h₁)
  have hkl : K≤L := by
    by_contra! h
    have h₀ := Nat.mul_le_mul_right E (show L+1≤K by omega)
    rw [add_mul,one_mul,he,mul_add K] at h₀
    rw [he] at hKG hl
    omega
  have hd : L=K+d := (Nat.add_sub_of_le hkl).symm
  obtain ⟨R,P,hr,hR,hP⟩ := gap_relation he hx hg hk hh hdiv hd
  have hd₀ : 0<d := by
    by_contra! h
    have h₀ : P*L=R := by simpa [show d=0 by omega] using hP
    have h₁ : (L:ℤ) ∣ R := ⟨P,h₀.symm.trans (mul_comm ..)⟩
    have h₂ : L ∣ R := by exact_mod_cast h₁
    have h₃ := Nat.le_of_dvd hr h₂
    exact hsize.not_gt (gap_large hk hg hR hkl
      ((Nat.pow_le_pow_left h₃ _).trans (Nat.pow_le_pow_right hr (by omega))))
  have h₁ : (L:ℤ)=K+d := by exact_mod_cast hd
  have h₂ : (E:ℤ)*R+G*K*(H+1)=H*G^2*K^2 := by exact_mod_cast hR
  have h₃ : P*L+(A:ℤ)+B=H*d^2*E+R := by
    unfold B A
    push_cast
    linear_combination hP
  have h₄ : E ≤ (P.toNat*(d+1)+A+B)*K := by
    have h₀ : P*L ≤ (P.toNat:ℤ)*L :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hi : H*d^2*E ≤ P.toNat*L+A+B := by
      exact_mod_cast (show (H:ℤ)*d^2*E ≤ (P.toNat:ℤ)*L+A+B by omega)
    have hj : L ≤ (d+1)*K := by
      rw [add_mul,one_mul]
      have := Nat.le_mul_of_pos_right d (show 0<K by omega)
      omega
    apply (Nat.le_mul_of_pos_left E (by positivity : 0<H*d^2)).trans
    apply hi.trans
    rw [add_mul,add_mul,mul_assoc]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left P.toNat hj)
      (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨P,hd₀,h₄,?_⟩
  by_cases hp : P ≤ (1+(c:ℤ)^2)*(B*(c+1)^n)^2
  · exact .inl hp
  have hp₀ : (1+(c:ℤ)^2)*(B*(c+1)^n)^2<P := lt_of_not_ge hp
  have hi : (L:ℤ)*(P*R-c^2*L+(A+B)*c)=(R-A)*(R-B) := by
    simpa only [A,B,c,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using
      gap_pair h₁ h₂ hP
  have hc : 0<c := by unfold c; positivity
  have ha : 0<A := by unfold A; positivity
  have hb : A<B := Nat.lt_add_of_pos_right (by positivity)
  have hz : ∃ i : ℕ, i<n ∧
      (x L R P A B c (i+1)=(A:ℤ)*c^i ∨ x L R P A B c (i+1)=(B:ℤ)*c^i) := by
    by_contra! h
    have hw := chain hi (by omega) (by omega) (by positivity) (by positivity)
      (by omega) hp₀ (fun i hi => fun h' => by
        rcases mul_eq_zero.mp h' with h'|h'
        · exact (h i hi).1 (sub_eq_zero.mp h')
        exact (h i hi).2 (sub_eq_zero.mp h'))
    exact hsize.not_gt (gap_large hk hg hR hkl (by exact_mod_cast hw))
  obtain ⟨i,hi,hz,hα⟩ := first_stop hi (by omega) (by omega) hz
  obtain ⟨α,hα',hα''⟩ : ∃ α : ℕ, (α=A ∨ α=B) ∧
      x L R P A B c (i+1)=(α:ℤ)*c^i := by
    rcases hα with h|h
    · exact ⟨A,Or.inl rfl,h⟩
    exact ⟨B,Or.inr rfl,h⟩
  have h₅ : P*L=(H:ℤ)*d^2*E+R-A-B := by omega
  obtain ⟨z,h₀,h₁,hrec,hE,hL⟩ := gap_reverse (by omega) hz hα'' h₅
  have h₆ : 0<P := (show 0 ≤ (1+(c:ℤ)^2)*(B*(c+1)^n)^2 by positivity).trans_lt hp₀
  have h₇ : (P.toNat:ℤ)=P := by omega
  have h₈ : P.toNat*L+A+B=H*d^2*E+R := by
    exact_mod_cast (show (P.toNat:ℤ)*L+A+B=H*d^2*E+R by rw [h₇]; exact h₃)
  refine .inr ⟨i+3,by omega,by omega,d,R,A,B,c,α,z,hd₀,hd,rfl,rfl,rfl,hα',h₈,h₀,h₁,?_,hE,hL⟩
  rw [h₇]
  exact hrec

end A211384ABC

#print axioms A211384ABC.gap_descent
