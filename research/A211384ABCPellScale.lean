import A211384ABCPellStop
import A211384ABCCubic

/-!
# Uniform height on the nonsmall half-index branch

For fixed n, suppose E^(n+1) ≥ H^(n+1) K^(n+2).
An orbit with small quotient P would give E ≤ (2P+12H)K,
bounding E by a polynomial in P and H. At E=a(q) this fails
uniformly whenever H and P are polynomial in the prime p=2q−1.
-/

namespace A211384ABC
open Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384

set_option maxHeartbeats 1700000

theorem orbit_ratio {E K L H P m : ℕ} (hk : 2≤K) (hr : StoppingOrbit E K L H P m) :
    E ≤ (2*P+16*H)*K := by
  obtain ⟨d,R,A,B,c,α,z,hd,hd',hl,_,_,hc,_,ha,hab,hb,_,hp,_⟩ := hr
  have h₁ : L ≤ 2*K := by omega
  have h₂ : c ≤ 2*H := by rw [hc,mul_comm H]; gcongr
  have h₃ : E ≤ A*E := Nat.le_mul_of_pos_left E ha
  have h₄ := Nat.mul_le_mul_left P h₁
  have h₅ : 16*H ≤ 16*H*K := Nat.le_mul_of_pos_right _ (by omega)
  rw [add_mul,mul_assoc]
  rw [mul_left_comm P 2] at h₄
  omega

theorem small_height {E K L H P m n : ℕ} (hk : 2≤K) (hh : 2≤H)
    (hr : StoppingOrbit E K L H P m) (he : H^(n+1)*K^(n+2) ≤ E^(n+1)) :
    E ≤ (2*P+16*H)^(n+2) := by
  let M := 2*P+16*H
  have h₀ := orbit_ratio hk hr
  have h₁ : K^(n+2) ≤ (M*K)^(n+1) :=
    (Nat.le_mul_of_pos_left _ (pow_pos (show 0<H by omega) (n+1))).trans
      (he.trans (Nat.pow_le_pow_left h₀ _))
  rw [pow_succ' K (n+1),mul_pow] at h₁
  have h₂ := Nat.le_of_mul_le_mul_right h₁ (pow_pos (show 0<K by omega) (n+1))
  exact h₀.trans ((Nat.mul_le_mul_left M h₂).trans (pow_succ' M (n+1)).symm.le)

theorem orbit_scale (D n T : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q K L H P m : ℕ,
      p+1=2*q → 2≤K → 2≤H → H≤p^D → StoppingOrbit (a q) K L H P m →
      H^(n+1)*K^(n+2) ≤ (a q)^(n+1) → p^T < P := by
  let j := 2*(D+T)+1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (SuperGrowth.superpolynomial (j*(n+2)))
  filter_upwards [eventually_ge_atTop (2*N),eventually_ge_atTop 36]
    with p hn hp q K L H P m he hk hh hh' hr hsize
  by_contra! hv
  have h₀ := small_height hk hh hr hsize
  have h₁ := hN q (by omega)
  rw [pow_mul] at h₁
  have h₂ : p ≤ q^2 := by nlinarith
  have hp₀ : 0<p := by omega
  have h₃ : P ≤ (q^2)^(D+T) := hv.trans ((Nat.pow_le_pow_right hp₀ (by omega)).trans
    (Nat.pow_le_pow_left h₂ _))
  have h₄ : H ≤ (q^2)^(D+T) := hh'.trans ((Nat.pow_le_pow_right hp₀ (by omega)).trans
    (Nat.pow_le_pow_left h₂ _))
  have h₅ : 2*P+16*H ≤ q^j := by
    unfold j
    rw [pow_succ',pow_mul]
    exact (show 2*P+16*H ≤ 18*(q^2)^(D+T) by omega).trans
      (Nat.mul_le_mul_right _ (by omega))
  exact h₁.not_ge (h₀.trans (Nat.pow_le_pow_left h₅ _))

theorem orbit_threshold (D n : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q K L H P m : ℕ,
      p+1=2*q → 2≤K → 2≤H → H≤p^D → m≤n+2 → StoppingOrbit (a q) K L H P m →
      H^(n+1)*K^(n+2) ≤ (a q)^(n+1) →
      (200*H)^(100*m) < P ∧ (heightThreshold (1/1000) : ℝ) ≤ A211384ABC.L P := by
  let T := (D+1)*(100*(n+2))
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [orbit_scale D n T,ht.eventually
    (eventually_ge_atTop (heightThreshold (1/1000) : ℝ)),eventually_ge_atTop 200]
    with p h hp hp' q K L H P m he hk hh hh' hm hr hs
  have h₁ := h q K L H P m he hk hh hh' hr hs
  have h₂ : 200*H ≤ p^(D+1) := by rw [pow_succ']; exact Nat.mul_le_mul hp' hh'
  have h₃ : 0<p := by omega
  have h₄ : 0<T := by unfold T; positivity
  refine ⟨?_,hp.trans (lmono h₃ ((Nat.le_self_pow h₄.ne' _).trans h₁.le))⟩
  apply lt_of_le_of_lt _ h₁
  unfold T
  rw [pow_mul p (D+1)]
  exact (Nat.pow_le_pow_left h₂ (100*m)).trans (Nat.pow_le_pow_right (by positivity)
    (Nat.mul_le_mul_left _ hm))

end A211384ABC

#print axioms A211384ABC.orbit_threshold
