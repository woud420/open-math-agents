import A211384ABCPhiFull
import A211384ABCPellGapModulus

/-!
# The part of a(p+1) outside a(p)

Write p+1=2q, E=a(q), F=a(q−1), X=a(p)=KF+1 and P=a(p+1).
If P divides NX, the excess P−X is at least X/N. Moreover E divides
N(K(E−F)−1). The two inequalities give a cubic lower bound for N.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000


variable {K E F G X P M N : ℕ}

theorem adjacent (hK : 2≤K) (hF : 0<F) (hG : 0<G)
    (hE : E=F+G) (hX : X=K*F+1) (hP : X<P) (hd : E∣P)
    (hN : 0<N) (h : P∣N*X) (hw : P≤X+M*E) :
    X≤2*N^3*M^2*G := by
  have hx : 0<X := by omega
  have he : 0<E := by omega
  have hm : 0<M := Nat.pos_of_mul_pos_right (show 0<M*E by omega)
  obtain ⟨s,hs⟩ := h
  have hs' : s<N := by
    apply Nat.lt_of_mul_lt_mul_left (a:=P)
    rw [←hs,mul_comm];exact Nat.mul_lt_mul_of_pos_right hP hN
  have h₀ : X≤N*M*E := by
    have h₁ := Nat.mul_le_mul_left P (show s+1≤N by omega)
    have h₂ := Nat.mul_le_mul_left N hw
    rw [mul_add,mul_one,←hs,mul_comm P N] at h₁
    rw [mul_add,←mul_assoc] at h₂
    omega
  have h₁ : 1<K*G := hK.trans (Nat.le_mul_of_pos_right _ hG)
  have h₂ : X+(K*G-1)=K*E := by rw [hE,mul_add];omega
  have h₃ : E∣N*(K*G-1) := by
    apply (Nat.dvd_add_right (show E∣N*X from hs ▸ hd.trans (dvd_mul_right ..))).mp
    rw [←mul_add,h₂]
    exact dvd_mul_of_dvd_right (dvd_mul_left ..) _
  have h₄ := Nat.le_of_dvd (Nat.mul_pos hN (show 0<K*G-1 by omega)) h₃
  have h₅ : E≤2*N^2*M*G := by
    rcases le_or_gt G F with hg|hg
    · have h₆ : K≤2*(N*M) := by
        apply Nat.le_of_mul_le_mul_right _ hF
        have := Nat.mul_le_mul_left (N*M) (show E≤2*F by omega)
        nlinarith only [this,h₀,hX]
      calc
        E ≤ N*(K*G) := h₄.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
        _ ≤ N*(2*(N*M)*G) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₆)
        _ = _ := by ring
    exact (show E≤2*G by omega).trans (Nat.mul_le_mul_right _
      ((Nat.le_mul_of_pos_right 2 (pow_pos hN 2)).trans (Nat.le_mul_of_pos_right _ hm)))
  exact h₀.trans ((Nat.mul_le_mul_left (N*M) h₅).trans_eq (by ring))

#print axioms adjacent
end A211384Bridge.Phi
