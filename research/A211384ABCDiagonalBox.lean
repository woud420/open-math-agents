import A211384ABCDiagonalBounds

/-!
# Size of the diagonal equation
-/

namespace A211384Bridge.Diagonal
open A211384ABC OAI.NumberTheory.ABC

set_option maxHeartbeats 3500000
set_option exponentiation.threshold 100000000

variable {H X D Q f r s j N z m b : ℕ}

theorem box
    (hn : 100≤N) (hh : 1<H) (hd : 0<D) (hd' : D≤N)
    (hq : 0<Q) (hq' : Q≤N) (hr : 0<r) (hs : s≤N^2*r)
    (hj : 0<j) (hj' : j≤r) (hz : 0<z) (hz' : z*H≤2*D*(4*r*s+j^2))
    (hm : 0 < m) (hb : 0 < b)
    (h₀ : 100000000*L N≤L H) (h₁ : 100000000*L j≤14*L H)
    (h₂ : 49999995*L H≤100000000*L r) (h₃ : 100000000*L r≤50000010*L H)
    (h₄ : 100000000*L m≤16*L H) (h₅ : 100000000*L b≤6*L H) :
    let M := z^2*j^2*Q*m^6
    let B := D*b^6
    ∃ n : ℕ, 100≤n ∧ n^10000≤r ∧ j≤n ∧ z≤n ∧ D≤n ∧ M≤n ∧ B≤n ∧ s≤n*r := by
  intro M B
  have hn₀ : 0<N := by omega
  have hh₀ : 0<H := by omega
  have hz₁ : z*H≤N^3*D*r^2 := by
    apply hz'.trans
    calc
      _ ≤ 2*D*(4*r*(N^2*r)+r^2) := by gcongr
      _ = (8*N^2+2)*D*r^2 := by ring
      _ ≤ (8*N^2+2*N^2)*D*r^2 := by
        have : 1≤N^2 := Nat.one_le_pow _ _ hn₀
        gcongr;omega
      _ = 10*N^2*D*r^2 := by ring
      _ ≤ N*N^2*D*r^2 := by gcongr;omega
      _ = _ := by ring
  have hd₁ := lmono hd hd'
  have hq₁ := lmono hq hq'
  have hz₂ := lmono (Nat.mul_pos hz hh₀) hz₁
  rw [lmul hz hh₀,lmul (by positivity) (by positivity),lmul (by positivity) hd,lpow,lpow] at hz₂
  norm_num at hz₂
  have hz₃ : 100000000*L z ≤ 24*L H := by linarith only [hz₂,h₀,hd₁,h₃]
  have hM : 0<M := by unfold M;positivity
  have hB : 0<B := by unfold B;positivity
  let n := N^2*j*z*M*B
  have nn := Nat.le_self_pow (by decide : 2≠0) N
  have nn₀ : 0<N^2 := by positivity
  have hN := Nat.le_mul_of_pos_right (N^2) hj
  have hJ := Nat.le_mul_of_pos_left j nn₀
  have hZ := Nat.le_mul_of_pos_left z (Nat.mul_pos nn₀ hj)
  have hZ' := Nat.le_mul_of_pos_right (N^2*j) hz
  have hM₁ := Nat.le_mul_of_pos_left M (show 0<N^2*j*z by positivity)
  have hM₂ := Nat.le_mul_of_pos_right (N^2*j*z) hM
  have hB₁ : B≤n := Nat.le_mul_of_pos_left _ (by positivity)
  have hB₂ : N^2*j*z*M≤n := Nat.le_mul_of_pos_right _ hB
  refine ⟨n,by omega,?_,by omega,by omega,by omega,by omega,hB₁,hs.trans (Nat.mul_le_mul_right _ (by omega))⟩
  have hn₁ : 0<n := by omega
  have hM₃ : L M = 2*L z+2*L j+L Q+6*L m := by
    unfold M
    rw [lmul (by positivity) (by positivity),lmul (by positivity) hq,
      lmul (by positivity) (by positivity),lpow,lpow,lpow]
    norm_num
  have hB₃ : L B = L D+6*L b := by
    unfold B
    rw [lmul hd (by positivity),lpow]
    norm_num
  by_contra! he
  have ht := lmono hr he.le
  rw [lpow,show n=N^2*j*z*M*B by rfl,lmul (by positivity) hB,
    lmul (by positivity) hM,lmul (by positivity) hz,lmul nn₀ hj,lpow] at ht
  norm_num at ht
  linarith only [h₀,h₁,h₂,h₄,h₅,hz₃,hd₁,hq₁,hM₃,hB₃,ht,lpos hh]

theorem equation (hx : j^2*X+(H+1)*s*j = (H+1)^2*s*r+j^2)
    (hj : j≤r) (hh : 1<H)
    (hz : (H-1)*z+D*(2*j*s)=D*(4*r*s+j^2))
    (ht : D*(X*H+1)=(H+1)*Q*f^6) (hmb : b*f=m*r) :
    let T := D*(4*r*s+j^2)+z-D*(2*j*s)
    (D*b^6)*(T*s*((T+z)*r-z*j)+j^2*z^2) = (z^2*j^2*Q*m^6)*r^6 := by
  intro T
  have ht₀ : T=z*H := by
    have h₀ := congrArg (fun u : ℕ => u*z) (show H-1+1=H by omega)
    simp only [add_mul,one_mul] at h₀
    unfold T
    rw [←hz,mul_comm z H]
    omega
  have ht₁ : z*j≤(T+z)*r :=
    Nat.mul_le_mul (Nat.le_add_left ..) hj
  have h₁ : (H+1)*(T*s*((T+z)*r-z*j)+j^2*z^2)=z^2*j^2*(X*H+1) := by
    have ht₂ := Nat.sub_add_cancel ht₁
    rw [ht₀] at ht₂ ⊢
    linear_combination (H+1)*z*H*s*ht₂-z^2*H*hx
  apply Nat.eq_of_mul_eq_mul_left (show 0<H+1 by omega)
  rw [mul_left_comm,h₁]
  have h₂ := congrArg (fun u : ℕ => u^6) hmb
  simp only [mul_pow] at h₂
  linear_combination z^2*j^2*b^6*ht + z^2*j^2*(H+1)*Q*h₂

end A211384Bridge.Diagonal
