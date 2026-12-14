import A211384GreedyBand

/-!
# The gap at p+1 when the quotient drops by at least three
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem drop_identity {E D L c : ℕ} (he : 4≤E) (hd : 2≤D) (hb : D≤3*E)
    (hl : L=D+1+c*(E-1)) (hc : 3≤c) (hm : L*E∣D^2-1) :
    D^2=L*E+1 ∧ c<9 := by
  have h₀ := Nat.mul_le_mul_right (E-1) hc
  have h₁ : D+3*E≤L+2 := by omega
  have h₂ : 0<L*E := Nat.mul_pos (by omega) (by omega)
  have h₃ : D^2<2*(L*E) := by
    have h₄ := Nat.mul_le_mul_left D hb
    have h₅ := Nat.mul_le_mul_right E h₁
    have h₆ := Nat.mul_le_mul_right E hb
    nlinarith only [h₄,h₅,h₆,he]
  obtain ⟨m,hm⟩ := hm
  have h₄ : 0<m := Nat.pos_of_mul_pos_left (show 0<L*E*m by rw [←hm];exact Nat.sub_pos_of_lt (by nlinarith))
  have h₅ : m<2 := Nat.lt_of_mul_lt_mul_left
    (show L*E*m<L*E*2 by rw [←hm,mul_comm _ 2];omega)
  rw [show m=1 by omega,mul_one] at hm
  have h₆ : D^2=L*E+1 := by omega
  refine ⟨h₆,?_⟩
  by_contra! h
  have h₇ := Nat.mul_le_mul_right (E-1) h
  have h₈ : 9*E+D≤L+8 := by omega
  have h₉ := Nat.mul_le_mul_right E h₈
  have h₁₀ := Nat.mul_le_mul_left D hb
  have h₁₁ := Nat.mul_le_mul_right E hb
  nlinarith only [h₆,h₉,h₁₀,h₁₁,he]

theorem drop_cases {E D L K : ℕ} (he : 4≤E) (hd : 2≤D) (hb : D≤3*E)
    (hl : L*E+K=K*E+1+D) (hk : L<K) (hc : 3∣K) (hc' : 3∣L)
    (hm : L*E∣D^2-1) :
    D^2=L*E+1 ∧
    ((K=L+3 ∧ (2*D-E)^2+8*E=13*E^2+4) ∨
      (K=9*E ∧ L+6=9*E ∧ D+1=3*E)) := by
  have h₀ : L=D+1+(K-L)*(E-1) := by
    rw [Nat.mul_sub,mul_one,Nat.sub_mul]
    have := Nat.mul_le_mul_right E hk.le
    have := Nat.le_mul_of_pos_right (K-L) (by omega : 0<E)
    rw [Nat.sub_mul] at this
    omega
  obtain ⟨h₁,h₂⟩ := drop_identity he hd hb h₀ (by omega) hm
  refine ⟨h₁,?_⟩
  rcases (by omega : K-L=3 ∨ K-L=6) with h|h
  · rw [h] at h₀
    have h₃ : L+2=D+3*E := by omega
    have h₄ : E≤2*D := by
      by_contra! h'
      nlinarith [Nat.mul_le_mul_left D h'.le]
    left
    refine ⟨by omega,?_⟩
    have h₅ : 2*D-E+E=2*D := Nat.sub_add_cancel h₄
    nlinarith only [h₁,congrArg (fun t => t*E) h₃,congrArg (fun t => t^2) h₅,
      congrArg (fun t => t*E) h₅]
  rw [h] at h₀
  have h₃ : L+5=D+6*E := by omega
  have h₄ : (D+1)*(D+2*E-1)=3*E*(D+2*E-1) := by
    have h₅ : D+2*E-1+1=D+2*E := by omega
    nlinarith only [h₁,congrArg (fun t => t*E) h₃,congrArg (fun t => t*D) h₅,
      congrArg (fun t => t*E) h₅,h₅]
  have := Nat.eq_of_mul_eq_mul_right (by omega : 0<D+2*E-1) h₄
  exact .inr ⟨by omega,by omega,this⟩

#print axioms drop_cases
end A211384Greedy
