import A211384ABCPellGapChain

/-!
# Rescaling a half-index orbit without assuming a unit gap at q

Multiplying the orbit by G sends its root coefficients to
A=Hj² and B=A+j(H+1), where j=G(L−K). The penultimate and
last values are integral after scaling. They need not encode
multiples of A.
-/

namespace A211384ABC

set_option maxHeartbeats 2000000

def ScaledOrbit (H j P m X : ℕ) : Prop :=
  ∃ A B c α J L : ℕ, ∃ z : ℕ → ℤ,
    A=H*j^2 ∧ B=A+j*(H+1) ∧ c=H*j ∧ (α=A ∨ α=B) ∧
    z 0=0 ∧ z 1=(c:ℤ)*α ∧
    (∀ i : ℕ, z (i+2)=(P:ℤ)*z (i+1)-(c:ℤ)^2*z i+((A:ℤ)+B)*(c:ℤ)^(i+2)) ∧
    z m=(J:ℤ)*(c:ℤ)^m ∧ z (m-1)=(L:ℤ)*(c:ℤ)^m ∧
    A*(j*(X*H+1)+c*L+J)=c*L*J+A*B ∧ X≤J*L

theorem gap_normalize {E F G K L H P m X : ℕ}
    (hh : 2≤H) (hg : 0<G) (hk : 0<K) (hx : X=K*F+1) (he : E=F+G)
    (hr : GapOrbit E G K L H P m) :
    0<G*(L-K) ∧ ScaledOrbit H (G*(L-K)) P m X := by
  obtain ⟨d,R,A,B,c,α,z,hd,hl,ha,hb,hc,hα,_,h₀,h₁,hz,hE,hL⟩ := hr
  rw [show L-K=d by omega]
  refine ⟨by positivity,G*A,G*B,c,G*α,G*H*d^2*E,G*L,fun i => (G:ℤ)*z i,
    by rw [ha]; ring,by rw [hb]; ring,by rw [hc]; ring,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rcases hα with rfl | rfl <;> simp
  · simp [h₀]
  · dsimp only; rw [h₁]; push_cast; ring
  · intro i; dsimp only; rw [hz]; push_cast; ring
  · dsimp only; rw [hE]; push_cast; ring
  · dsimp only; rw [hL]; push_cast; ring
  · rw [hx,he,hl,hc,hb,ha]; ring
  have h₀' : X≤E*K := by rw [hx,he,add_mul,mul_comm F]; have := Nat.mul_pos hg hk; omega
  have h₁' : E≤G*H*d^2*E := Nat.le_mul_of_pos_left _ (by positivity)
  exact h₀'.trans (Nat.mul_le_mul h₁' ((by omega : K≤L).trans (Nat.le_mul_of_pos_left _ hg)))

private theorem scaled_upper {z : ℕ → ℤ} {P c A B α : ℤ}
    (hc : 2 ≤ c) (ha : 0<A) (hab : A<B) (hb : B≤4*c^2) (hα : α=A ∨ α=B)
    (hp : (100*c)^3≤P) (h₀ : z 0=0) (h₁ : z 1=c*α)
    (hz : ∀ i : ℕ, z (i+2)=P*z (i+1)-c^2*z i+(A+B)*c^(i+2)) (i : ℕ) :
    |z i| ≤ (2*P)^i := by
  have hP : 2*c ≤ P := by nlinarith [show c^2≥1 by nlinarith]
  have hP' : 0 ≤ P := by omega
  have hα₀ : 0 < α := by omega
  have hs : c^2+(A+B)*c^2 ≤ 2*P^2 := by
    have h₂ : 3*c^2 ≤ P := by nlinarith [show c^2≥0 by positivity]
    nlinarith only [mul_le_mul_of_nonneg_right (show 1+A+B≤9*c^2 by nlinarith)
      (sq_nonneg c),pow_le_pow_left₀ (by positivity) h₂ 2,sq_nonneg P]
  induction i using Nat.twoStepInduction with
  | zero => simp [h₀]
  | one =>
    rw [h₁,pow_one,abs_of_nonneg (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (show α≤4*c^2 by omega) (by omega : 0≤c),
      hp,hP',show 0≤c^3 by positivity]
  | more i ih ih' =>
    have ht := mul_le_mul_of_nonneg_left ih' hP'
    have hr := mul_le_mul_of_nonneg_left ih (sq_nonneg c)
    have hu : (A+B)*c^(i+2) ≤ ((A+B)*c^2)*(2*P)^i := by
      rw [pow_add,mul_comm (c^i),←mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) (by omega) _)
        (mul_nonneg (by omega) (sq_nonneg _))
    have hv := mul_le_mul_of_nonneg_right hs (show 0 ≤ (2*P)^i by positivity)
    rw [hz]
    apply (abs_add_le ..).trans
    apply (add_le_add_left (abs_sub ..) _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hP',abs_of_nonneg (sq_nonneg c),
      abs_of_nonneg (show 0 ≤ (A+B)*c^(i+2) from mul_nonneg (by omega) (by positivity))]
    rw [pow_succ] at ht
    rw [pow_add (2*P)]
    linarith only [ht,hr,hu,hv]

theorem scaled_height {z : ℕ → ℤ} {P c A B α J L X m : ℕ}
    (hc : 2 ≤ c) (ha : 0<A) (hab : A<B) (hb : B≤4*c^2) (hα : α=A ∨ α=B)
    (hm : 3 ≤ m) (hp : (100*c)^(100*m)<P)
    (h₀ : z 0=0) (h₁ : z 1=(c:ℤ)*α)
    (hz : ∀ i : ℕ, z (i+2)=(P:ℤ)*z (i+1)-(c:ℤ)^2*z i+((A:ℤ)+B)*(c:ℤ)^(i+2))
    (he : z m=(J:ℤ)*(c:ℤ)^m) (hl : z (m-1)=(L:ℤ)*(c:ℤ)^m)
    (hx : X≤J*L) : X≤P^(2*m+2) := by
  have hp₀ : (100*c)^3≤P :=
    (Nat.pow_le_pow_right (by omega) (by omega : 3≤100*m)).trans hp.le
  have hp₁ : 2^m≤P := (Nat.pow_le_pow_left (by omega : 2≤100*c) m).trans
    ((Nat.pow_le_pow_right (by omega) (by omega : m≤100*m)).trans hp.le)
  have hu (i n : ℕ) (hi : i ≤ m) (he : z i=(n:ℤ)*(c:ℤ)^m) : n ≤ P^(m+1) := by
    have h := scaled_upper (by exact_mod_cast hc) (by exact_mod_cast ha)
      (by exact_mod_cast hab) (by exact_mod_cast hb) (by exact_mod_cast hα)
      (by exact_mod_cast hp₀) h₀ h₁ hz i
    rw [he,abs_of_nonneg (by positivity)] at h
    have h' : n*c^m ≤ (2*P)^i := by exact_mod_cast h
    apply (Nat.le_mul_of_pos_right n (show 0<c^m by positivity)).trans
    apply h'.trans
    apply (Nat.pow_le_pow_right (by omega) hi).trans
    rw [mul_pow,pow_succ']
    exact Nat.mul_le_mul_right _ hp₁
  exact hx.trans ((Nat.mul_le_mul (hu m J le_rfl he) (hu (m-1) L (by omega) hl)).trans
    (by rw [←pow_add,show m+1+(m+1)=2*m+2 by omega]))

end A211384ABC

#print axioms A211384ABC.gap_normalize
#print axioms A211384ABC.scaled_height
