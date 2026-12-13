import A211384ExactDouble

/-!
# When the two multipliers differ by at most two

For X=a(p), k=a(2p)/X and l=a(2p−2)/(X−1), write X−1=kU.
At an exact square, l divides (k−l)U+2. This yields an upper bound
on k in terms of X whenever the step at 2p−1 is small.
-/

namespace A211384ExactCRT
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1200000

theorem residue {p k l U : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) (hk : a (2*p) = k*a p)
    (hl : a (2*(p-1)) = l*a (p-1)) (hU : a (p-1) = k*U) :
    l ∣ (k-l)*U+2 ∧ l ≤ (k-l)*U+2 ∧ k*(l-2) ≤ (k-l)*a (p-1) := by
  obtain ⟨_,_,hl₂,hlk,_,hd,_⟩ := A211384ExactDouble.pair hp hp3 he hk hl
  have hu := OMA.A211384.prime_increment p hp3 hp
  have h₀ := Nat.mul_le_mul_right U hlk.le
  have h₁ : l ∣ (k-l)*U+2 := by
    apply (Nat.dvd_add_right (dvd_mul_right l U)).mp
    rw [Nat.sub_mul,show l*U+(k*U-l*U+2)=a p+1 by omega]
    exact hd
  have h₂ := Nat.le_of_dvd (by omega : 0 < (k-l)*U+2) h₁
  refine ⟨h₁,h₂,?_⟩
  rw [hU,mul_left_comm (k-l)]
  exact Nat.mul_le_mul_left k (by omega)

theorem small {p k l : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) (hk : a (2*p) = k*a p)
    (hl : a (2*(p-1)) = l*a (p-1)) (hs : A211384Jump.jump p ≤ a p) :
    (k=l+1 ∧ k*(k-3) ≤ a (p-1)) ∨ (k=l+2 ∧ k*(k-4) ≤ 2*a (p-1)) := by
  obtain ⟨_,_,_,_,⟨U,hU⟩,_,hd⟩ := A211384ExactDouble.pair hp hp3 he hk hl
  have h := (residue hp hp3 he hk hl hU).2.2
  rcases hd hs with h₁ | h₂
  · rw [show l-2=k-3 by omega,show k-l=1 by omega,one_mul] at h
    exact Or.inl ⟨h₁,h⟩
  rw [show l-2=k-4 by omega,show k-l=2 by omega] at h
  exact Or.inr ⟨h₂,h⟩

theorem force_jump {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) (hk : a (2*p) = k*a p)
    (hbig : 2*a (p-1) < k*(k-4)) :
    a p < A211384Jump.jump p ∧ a p < modulus (2*p-1) := by
  obtain ⟨l,hl⟩ := term_dvd (dvd_mul_left (p-1) 2)
  rw [mul_comm _ l] at hl
  have h₁ := (A211384Jump.window hp hp3 hk hl).2.1
  suffices a p < A211384Jump.jump p from ⟨this,this.trans_le h₁⟩
  by_contra! h
  rcases small hp hp3 he hk hl h with ⟨_,h₂⟩|⟨_,h₂⟩
  · have := Nat.mul_le_mul_left k (show k-4 ≤ k-3 by omega)
    omega
  omega

end A211384ExactCRT
