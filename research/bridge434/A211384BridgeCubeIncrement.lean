import A211384BridgeCubeDivisor

/-!
# An upper cube with square base forces a large inherited square

The next term P after a(p) divides a(p−1) V. Its factor inherited
from a(p−1) divides the increment j, and the other factor divides
H(j−1)−1. This supplies the large divisor used in the congruence argument.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 A211384ABC
set_option maxHeartbeats 2200000

namespace UpperCube
variable {H X Y P V E Q Z j r : ℕ}

theorem increment_decomposition (h : 1<H) (hx : X=Y+1) (hv : V=X*H+1)
    (hp : X<P) (hj : P=Y+j) (hd : P ∣ Y*V) :
    ∃ Q Z : ℕ, 0<Q ∧ 0<Z ∧ Q ∣ V ∧ H ∣ Z*Q+1 ∧
      X≤j*Q ∧ Z*Q≤H*j ∧ Q≤H*j := by
  obtain ⟨g,Q,hg,hq,hgq⟩ := Nat.dvd_mul.mp hd
  have hj' : g ∣ j := (Nat.dvd_add_right hg).mp (by rw [←hj,←hgq];exact dvd_mul_right ..)
  have hq' := Nat.pos_of_mul_pos_left (show 0<g*Q by omega)
  have h₀ : Q ∣ P := by rw [←hgq];exact dvd_mul_left ..
  have h₁ : V<H*P := by
    linarith only [hv,h,Nat.mul_le_mul_left H (show X+1≤P by omega)]
  have h₂ := Nat.dvd_sub (dvd_mul_of_dvd_right h₀ H) hq
  obtain ⟨Z,hZ⟩ := h₂
  have hz := Nat.pos_of_mul_pos_left (show 0<Q*Z by omega)
  have h₃ : Z*Q+1=H*(j-1) := by
    rw [Nat.mul_sub,Nat.mul_one,mul_comm Z]
    have h₄ : H*P=H*j+H*Y := by rw [hj]; ring
    have h₅ : V=H+H*Y+1 := by rw [hv,hx];ring
    omega
  have h₄ : Z*Q≤H*j := by
    have h₅ := Nat.mul_le_mul_left H (Nat.sub_le j 1)
    omega
  exact ⟨Q,Z,hq',hz,hq,⟨_,h₃⟩,
    hp.le.trans (hgq ▸ Nat.mul_le_mul_right Q (Nat.le_of_dvd (by omega) hj')),
    h₄,(Nat.le_mul_of_pos_left Q hz).trans h₄⟩

theorem cube_square (h : 1<H) (hl : 100000*L 2≤L H)
    (hx : 999*L H<334*L X) (hy : 332*L X<1000*L H)
    (hr : r.Prime) (he : E=r^2) (h₀ : X^33<E^100)
    (hx' : X=Y+1) (hp : X<P) (hj : P≤Y+4*E) (hd : P ∣ Y*(X*H+1))
    (hv : X*H+1=(H+1)*E^3) :
    ∃ u : ℕ, H+1=u^2 := by
  obtain ⟨Q,Z,hq,hz,hq',hd',hxq,hzq,hqh⟩ := increment_decomposition h hx' rfl hp
    (Nat.add_sub_of_le (show Y≤P by omega)).symm hd
  have h₁ : E^3≤X := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<H by omega)
    linarith only [hv,show 1≤E^3 from one_le_pow₀ (show 1≤E by rw [he];exact one_le_pow₀ hr.one_lt.le)]
  have h₂ := hr.pos
  have hE : 0<E := by rw [he];positivity
  have hX : 0<X := by omega
  have hH : 0<H := by omega
  have ht : r^6 ≡ 1 [MOD H] := by
    have h₃ : H ≡ 0 [MOD H] := Nat.modulus_modEq_zero
    have h₄ := (h₃.mul_left X).add_right 1
    rw [hv,mul_zero,zero_add] at h₄
    have h₅ := ((h₃.add_right 1).mul_right (E^3)).symm.trans h₄
    rw [zero_add,one_mul,he,←pow_mul] at h₅
    exact h₅
  have ha := lmono (pow_pos hX 33) h₀.le
  have hb := lmono (pow_pos hE 3) h₁
  have hc := congrArg L he
  have hd₀ := lmono hX (hxq.trans (Nat.mul_le_mul_right Q (show P-Y≤4*E by omega)))
  have he₀ := lmono (Nat.mul_pos hz hq)
    (hzq.trans (Nat.mul_le_mul_left H (show P-Y≤4*E by omega)))
  have hf₀ := lmono hq (hqh.trans (Nat.mul_le_mul_left H (show P-Y≤4*E by omega)))
  rw [lpow,lpow] at ha
  rw [lpow] at hb hc
  rw [lmul (by positivity) hq,lmul (by decide) hE,log_four] at hd₀
  rw [lmul hz hq,lmul hH (by positivity),lmul (by decide) hE,log_four] at he₀
  rw [lmul hH (by positivity),lmul (by decide) hE,log_four] at hf₀
  norm_num at ha hb hc
  rw [hv,he,←pow_mul] at hq'
  exact square_of_large_divisor h hl hr
    (by linarith only [ha,hc,hx,lpos h])
    (by linarith only [hb,hc,hy,lpos h])
    hz (by linarith only [hd₀,he₀,hb,hl,hx,lpos h]) hq'
    (by linarith only [hd₀,hb,hx,hl,lpos h])
    (by linarith only [hf₀,hb,hy,hl,lpos h]) ht hd'

end UpperCube

#print axioms UpperCube.cube_square

end A211384Bridge
