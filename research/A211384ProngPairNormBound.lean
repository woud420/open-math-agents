import A211384ProngPairNorm
import A211384GreedyDiagonal

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem norm_factor {K D F d : ℕ} (hd : 2≤D)
    (h₀ : D^2=K*F+1+D+1)
    (hp : K*F+1+D∣d*(K*F)) : ∃ t, t*(D-1)=d := by
  have h₁ : K*F=(D+1)*(D-2) := by
    apply Nat.add_right_cancel (m:=D+2)
    have h₂ := Nat.sub_add_cancel hd
    nlinarith only [h₀,h₂,congrArg (fun x => D*x) h₂]
  have h₂ : K*F+1+D=(D+1)*(D-1) := by
    have h₃ := Nat.sub_add_cancel (show 1≤D by omega)
    nlinarith only [h₀,h₃,congrArg (fun x => D*x) h₃]
  rw [h₂,h₁,mul_left_comm d] at hp
  have h₃ := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<D+1) hp
  have h₄ := Nat.dvd_sub (dvd_mul_left (D-1) d) h₃
  rw [←Nat.mul_sub,show D-1-(D-2)=1 by omega,mul_one] at h₄
  obtain ⟨t,ht⟩ := h₄
  exact ⟨t,by rw [mul_comm,ht]⟩

theorem cubic_factor {D F E K L m h d u v : ℕ} (hf : 32≤F)
    (hE : E=F+1) (hD : D^2=L*E+1) (hd₀ : 2≤D)
    (hp : L*E∣d*(K*F)) (hl : L*E=K*F+1+D)
    (hm : 0< m) (hu : 2≤u)
    (hk : m*u=K) (hd : d*v=K*F+2)
    (hh : 2≤h) (hh' : E≤41*h^2)
    (h₂ : d=m*F+h)
    (hK : (K=E+2 ∧ D=E+1) ∨ K=L+3 ∨ (K=9*E ∧ D+1=3*E))
    (hd₁ : D≤3*E) :
    E^2≤13448*h^3 := by
  by_cases hs : h≤8
  · have h₀ := Nat.pow_le_pow_left hh' 2
    have h₁ := Nat.mul_le_mul_right (h^3) hs
    nlinarith only [h₀,h₁]
  by_cases hF : h≤F
  swap
  · have h₀ := Nat.pow_le_pow_left (show E≤h by omega) 2
    have h₁ := Nat.mul_le_mul_left (h^2) hh
    nlinarith only [h₀,h₁]
  rw [hl] at hD hp
  obtain ⟨t,ht⟩ := norm_factor hd₀ hD hp
  have h₀ : K≤9*E := by
    rcases hK with hK|hK|hK
    · omega
    · rw [hK,hE,mul_add L,mul_one,add_mul L] at hl
      omega
    omega
  have h₁ : m^2≤10*h := by
    have h₃ : v<u := by
      by_contra! h'
      have h₅ := Nat.mul_le_mul (show m*F+2≤d by omega) h'
      rw [add_mul,mul_right_comm m F u,hk,hd] at h₅
      omega
    have h₄ := Nat.mul_le_mul_left (m*F) (show v+1≤u by omega)
    have h₅ : m*F≤h*u := by rw [h₂] at hd;nlinarith only [h₄,hd,hk,congrArg (fun x => F*x) hk,Nat.mul_le_mul_left h h₃.le]
    apply Nat.le_of_mul_le_mul_right _ (show 0<F by omega)
    nlinarith only [Nat.mul_le_mul_left m h₅, Nat.mul_le_mul_left h (show K≤10*F by omega),
      congrArg (fun x => h*x) hk]
  rcases hK with hK|hK|hK
  · have h₃ : D-1=F+1 := by omega
    rw [h₃,mul_add,mul_one] at ht
    have h₄ : t=m := by
      rcases lt_trichotomy t m with ht'|ht'|ht'
      · have := Nat.mul_le_mul_right F (show t+1≤ m by omega)
        have h₅ : m≤h := by by_contra! hn;nlinarith only [h₁,hn,Nat.mul_le_mul_left m (show 10≤ m by omega)]
        nlinarith
      · exact ht'
      have := Nat.mul_le_mul_right F (show m+1≤t by omega)
      nlinarith
    subst t
    have h₅ : m=h := by omega
    have h₇ : m∣2 := by
      have h₈ := Nat.dvd_sub (dvd_mul_of_dvd_left (show m∣d by rw [h₂,←h₅];exact dvd_add (dvd_mul_right ..) dvd_rfl) v)
        (dvd_mul_of_dvd_left (show m∣K from ⟨u,hk.symm⟩) F)
      simpa [hd] using h₈
    have := Nat.le_of_dvd (by decide : 0<2) h₇
    omega
  · have h₃ : D^2+2*E=D*E+3*E^2+1 := by
      have h₄ : L+2=D+3*E := by rw [hK,hE,mul_add L,mul_one,add_mul L] at hl;omega
      nlinarith only [hD,hl,congrArg (fun x => x*E) h₄]
    have h₄ : m≤h := by by_contra! hn;nlinarith only [h₁,hn,hs,Nat.mul_le_mul_left m (show 10≤ m by omega)]
    have h₅ := balanced_norm hf hE h₃ (ht.trans h₂) (by omega) hm h₄ hF
    nlinarith only [Nat.pow_le_pow_left h₅ 2,Nat.mul_le_mul_left (h^2) h₁,Nat.zero_le (h^3)]
  have h₃ : D-1=3*F+1 := by omega
  rw [h₃,mul_add,mul_one] at ht
  have h₄ : m≤h := by by_contra! hn;nlinarith only [h₁,hn,hs,Nat.mul_le_mul_left m (show 10≤ m by omega)]
  rcases lt_or_ge (3*t) m with h₅|h₅
  · have := Nat.mul_le_mul_right F (show 3*t+1≤ m by omega)
    nlinarith
  rcases h₅.eq_or_lt with h₆|h₆
  · nlinarith
  have := Nat.mul_le_mul_right F (show m+1≤3*t by omega)
  nlinarith

#print axioms cubic_factor
end A211384Prong
