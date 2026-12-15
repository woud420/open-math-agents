import A211384ProngCubic

/-!
# Fixed boxes for counting the crossings

Let E=⌊p²/2⌋. Take s/p in [1.25,4/3] with (E mod s)/p in
[.025,.05], and t/p in [1.05,1.1] with (E mod t)/p in [.2,.35].
The second rectangle fits entirely inside the prime step for s.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem outer_rect {p s : ℕ} (hp : 100≤p)
    (h₀ : 5*p≤4*s) (h₁ : 3*s≤4*p)
    (h₂ : p≤40*(p^2/2%s)) (h₃ : 20*(p^2/2%s)≤p) :
    let i := p^2/2/s
    p*(p-1)≤2*(i*(s-1)) ∧ 2*(i*s)<p^2 ∧
    10*(2*(i*(s-1)))+7*p+10≤10*p^2 ∧ 10*p^2≤10*(2*(i*s))+p+10 := by
  intro i
  have h₄ := Nat.div_add_mod (p^2/2) s
  rw [mul_comm s] at h₄
  have h₅ : 10*i≤4*p := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<p)
    have h₆ := Nat.mul_le_mul_left i h₀
    change i*s+p^2/2%s=p^2/2 at h₄
    nlinarith only [h₆,show 2*(i*s)≤p^2 by omega]
  change i*s+p^2/2%s=p^2/2 at h₄
  have h₇ : 20*i≥7*p+10 := by
    have h₈ := Nat.mul_le_mul_left i h₁
    by_contra! h
    have h₉ := Nat.mul_le_mul_right p h.le
    nlinarith only [h₉,h₈,show 10*p^2≤20*(i*s)+p+10 by omega,hp,
      Nat.mul_le_mul_right p hp]
  have := Nat.le_mul_of_pos_right i (by omega : 0<s)
  rw [Nat.mul_sub p p,Nat.mul_sub i s,mul_one,mul_one,←sq]
  omega

theorem inner_rect {p t s : ℕ} (hp : 100≤p)
    (h₀ : 5*p≤4*s) (h₁ : 3*s≤4*p)
    (h₂ : p≤40*(p^2/2%s)) (h₃ : 20*(p^2/2%s)≤p)
    (h₄ : 21*p≤20*t) (h₅ : 10*t≤11*p)
    (h₆ : p≤5*(p^2/2%t)) (h₇ : 20*(p^2/2%t)≤7*p) :
    let i := p^2/2/s
    let k := 2*(p^2/2/t)
    2*(i*(s-1))≤k*t ∧ k*t<(k+1)*(t-1) ∧ (k+1)*(t-1)≤2*(i*s) := by
  intro i k
  obtain ⟨_,_,h₈,h₉⟩ := outer_rect hp h₀ h₁ h₂ h₃
  have h₁₀ := Nat.div_add_mod (p^2/2) t
  rw [mul_comm t] at h₁₀
  have h₁₁ : k*t≤p^2 := by unfold k;rw [mul_assoc];omega
  have h₁₂ : 10*p^2≤10*(k*t)+7*p+10 := by unfold k;rw [mul_assoc];omega
  have h₁₃ : 5*p^2≥5*(k*t)+2*p := by unfold k;rw [mul_assoc];omega
  have h₁₄ : k≤p := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<p)
    rw [←sq]
    exact (Nat.mul_le_mul_left _ (by omega : p≤t)).trans h₁₁
  have h₁₅ : 5*k≥4*p := by
    by_contra! h
    have h₁₆ := Nat.mul_le_mul_left k h₅
    have h₁₇ := Nat.mul_le_mul_right p h.le
    nlinarith only [h₁₆,h₁₇,h₁₂,hp,Nat.mul_le_mul_right p hp]
  rw [Nat.mul_sub (k+1),mul_one,add_mul,one_mul]
  unfold i;omega

#print axioms outer_rect
#print axioms inner_rect
end A211384Prong
