import A211384ABCPellReverse

/-!
# The recurrence at a stopping root in natural variables

The first vanishing product of a half-index chain determines a
reversed orbit of length m=i+3. The identities use only divisibility
and the original additive step, without any size assumption on H.
-/

namespace A211384ABC
open A211384BoxHalf

set_option maxHeartbeats 2100000

def StoppingOrbit (E K L H P m : ℕ) : Prop :=
  ∃ d R A B c α : ℕ, ∃ z : ℕ → ℤ,
    0<d ∧ d≤2 ∧ L=K+d ∧ A=H*d^2 ∧ B=A+d*(H+1) ∧ c=H*d ∧
    2≤c ∧ 0<A ∧ A<B ∧ B≤4*c ∧ (α=A ∨ α=B) ∧
    P*L+A+B=A*E+R ∧
    z 0=0 ∧ z 1=(c:ℤ)*α ∧
    (∀ j : ℕ, z (j+2)=(P:ℤ)*z (j+1)-(c:ℤ)^2*z j+((A:ℤ)+B)*(c:ℤ)^(j+2)) ∧
    z m=(A:ℤ)*E*(c:ℤ)^m ∧ z (m-1)=(L:ℤ)*(c:ℤ)^m

private theorem init_pair {E H K d L R P : ℤ}
    (hd : L=K+d) (hR : E*R + K*(H+1)=H*K^2)
    (hP : P*L=H*d^2*E+R-2*H*d^2-d*(H+1)) :
    L*(P*R-(H*d)^2*L+(H*d^2+(H*d^2+d*(H+1)))*(H*d))=
    (R-H*d^2)*(R-(H*d^2+d*(H+1))) := by
  linear_combination R*hP + H*d^2*hR +
    (-H^2*d^2*(L+K+d)+(H*d^2+(H*d^2+d*(H+1)))*(H*d))*hd

theorem stopping_orbit {E K L H n : ℕ} (hh : 2≤H) (hr : ChainRoot E K L H n) :
    ∃ P m : ℕ, cutoff H n < P ∧ 3≤m ∧ m≤n+2 ∧
      StoppingOrbit E K L H P m ∧ ∀ r : ℕ, r≤n → m≤r+2 → ChainRoot E K L H r := by
  obtain ⟨d,R,hd,hd',hl,hR,hR',P,hp,hp',h⟩ := hr
  let A := H*d^2
  let B := A+d*(H+1)
  let c := H*d
  have ha : 0<A := Nat.mul_pos (by omega) (pow_pos hd _)
  have hb : A<B := Nat.lt_add_of_pos_right (Nat.mul_pos hd (Nat.succ_pos _))
  have hc : 2≤c := hh.trans (Nat.le_mul_of_pos_right H hd)
  have hbc : B ≤ 4*c := by
    unfold B A c
    rcases show d=1 ∨ d=2 by omega with rfl|rfl <;> nlinarith
  have he : (L:ℤ)=K+d := by exact_mod_cast hl
  have h₀ : (E:ℤ)*R+K*(H+1)=H*K^2 := by exact_mod_cast hR'
  have h₁ := init_pair he h₀ hp'
  obtain ⟨i,hi,hz,hα⟩ := first_stop h₁ (by omega) (by omega) h
  refine ⟨P.toNat,i+3,by omega,by omega,by omega,?_,?_⟩
  · have h₂ : (P.toNat:ℤ)=P := by omega
    have ha' : (A:ℤ)=(H:ℤ)*d^2 := by simp [A]
    have hb' : (B:ℤ)=(H:ℤ)*d^2+d*(H+1) := by simp [B,ha']
    have hc' : (c:ℤ)=(H:ℤ)*d := by simp [c]
    have h₃ : P*L=(A:ℤ)*E+R-A-B := by rw [ha',hb',hp']; ring
    have h₄ : P.toNat*L+A+B=A*E+R := by
      have h' : (P.toNat:ℤ)*L+A+B=A*E+R := by rw [h₂]; linarith
      exact_mod_cast h'
    rw [← hb',← ha'] at hz hα
    obtain ⟨α,hα',hα''⟩ : ∃ α : ℕ, (α=A ∨ α=B) ∧
        x L R P A B c (i+1)=(α:ℤ)*c^i := by
      rw [hc']
      rcases hα with hα|hα
      · exact ⟨A,Or.inl rfl,hα⟩
      exact ⟨B,Or.inr rfl,hα⟩
    rw [← hc'] at hz
    obtain ⟨z,hz₀,hz₁,hrec,hE,hL⟩ := reverse_orbit (by omega) hz hα'' h₃
    refine ⟨d,R,A,B,c,α,z,hd,hd',hl,rfl,rfl,rfl,hc,ha,hb,hbc,hα',h₄,hz₀,hz₁,?_,hE,hL⟩
    rw [h₂]
    exact hrec
  intro r hr hm
  have hcut : cutoff H r ≤ cutoff H n := by unfold cutoff; gcongr
  exact ⟨d,R,hd,hd',hl,hR,hR',P,by omega,hp',i,by omega,hα⟩

theorem stopping_identity {X K E H A B d c L : ℕ}
    (hx : X=K*(E-1)+1) (he : 0<E) (hl : L=K+d)
    (ha : A=H*d^2) (hb : B=A+d*(H+1)) (hc : c=H*d) :
    d*(X*H+1)+c*L+A*E=c*L*E+B := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [hj] at hx ⊢
  rw [Nat.succ_sub_one] at hx
  rw [hx,hl,hb,ha,hc,Nat.succ_eq_add_one]
  ring

end A211384ABC

#print axioms A211384ABC.stopping_orbit
#print axioms A211384ABC.stopping_identity
