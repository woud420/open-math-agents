import A211384ABCResidual

/-!
# Height left after removing the common radical and sixth powers

When the product of primes of multiplicity one to five is small,
UV and H²−1 agree up to squares and factors whose product is
less than the hundredth root of H.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Finset

set_option maxHeartbeats 3500000
set_option exponentiation.threshold 6000

theorem thin {A B X Y H : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/20000) : ℝ) ≤ L X) (hl : 50000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 20000) :
    let T := (Y*H+1)*(X*H+1)
    let G := radical (Nat.gcd (X*Y) T)
    let P := ∏ r ∈ outside (A*B) (X*Y) \ light (A*B) (X*Y) 5, r
    100 * (L T + 2*L H - 2*L G - 6*L P) < L H := by
  intro T G P
  let U := Y*H+1
  let V := X*H+1
  have hU : U = Y*H+1 := rfl
  have hV : V = X*H+1 := rfl
  have hu : 0 < U := by omega
  have hv : 0 < V := by omega
  have hX : 0 < X := by omega
  have hH : 0 < H := by omega
  have hB : 0 < B := by rw [hb]; positivity
  have hA : X ≤ A := by rw [ha]; exact Nat.le_mul_of_pos_right _ hu
  have hXV : X ≤ V := (Nat.le_mul_of_pos_right _ hH).trans (Nat.le_succ _)
  have hxA := lmono hX hA
  have h₁ := log_radical_bound (1/20000) (by norm_num) (by norm_num) B 1 A
    hB (by decide) (by rw [ha,hb,hx]; ring) (by simp) (ht.trans hxA)
  rw [mul_one,mul_comm B A] at h₁
  change (1-1/20000)*L A < L (radical (A*B)) at h₁
  have h₂ := log_radical_bound (1/20000) (by norm_num) (by norm_num) U H V
    hu hH (by rw [hU,hV,hx]; ring)
    (by rw [hU,Nat.coprime_mul_right_add_left]; exact Nat.coprime_one_left _)
    (ht.trans (lmono hX hXV))
  rw [mul_right_comm U H V] at h₂
  change (1-1/20000)*L V < L (radical (U*V*H)) at h₂
  have h₃ : (1-1/20000)*L A < gain A B X Y + 2*L X := by
    have hm := rad_le (Nat.mul_pos hX hy)
    rw [lmul hX hy] at hm
    unfold gain
    linarith only [h₁,hm,lmono hy (show Y ≤ X by omega)]
  have hab : A*B = X*Y*(U*V) := by rw [ha,hb,hU,hV]; ring
  have huv := Nat.mul_pos hu hv
  have hxy := Nat.mul_pos hX hy
  have h₄ : L A ≤ L X + L V := (geometry hx hy hh hU hV ha).1
  have h₅ := (geometry hx hy hh hU hV ha).2
  have h₆ : L V ≤ L A := by
    apply lmono hv
    rw [ha,hV]
    have hm := Nat.mul_le_mul_left H (show 1 ≤ Y from hy)
    rw [mul_one] at hm
    exact (Nat.add_le_add (Nat.mul_le_mul_left X (show H ≤ Y*H by rwa [mul_comm Y])) hX).trans
      (by rw [mul_add,mul_one])
  have h₇ := rad_mul huv hH
  have h₈ := rad_le hH
  have h₉ := compare_radicals hx hy hh hU hV ha hb
  have h₁₀ : L (U*V) = L A - L X + L V := by
    rw [lmul hu hv,ha,← hU,lmul hX hu]
    ring
  have hvu : V ≤ U*2 := by
    rw [hV,hU,hx]
    have := Nat.le_mul_of_pos_left H hy
    nlinarith
  have hv' := lmono hv hvu
  rw [lmul hu (by decide)] at hv'
  have hx' : L A = L X + L U := by rw [ha,hU,lmul hX hu]
  have hp := lpos (by decide : 1 < (2:ℕ))
  have hbound := mass_estimate huv hxy hab 5
  norm_num at hbound
  have h₁₁ := lmono (pow_pos (mass_pos ..) 20000) (not_lt.mp hm)
  rw [lpow] at h₁₁
  norm_num at h₁₁
  have heq : P * mass (A*B) (X*Y) 5 = ∏ r ∈ outside (A*B) (X*Y), r :=
    Finset.prod_sdiff (f:=id) (show light (A*B) (X*Y) 5 ⊆ outside (A*B) (X*Y) from filter_subset _ _)
  have hP : 0 < P := prod_pos fun _ hr =>
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_sdiff.mp hr).1).1).pos
  have ht' : 0 < A*B := by rw [hab]; exact Nat.mul_pos hxy huv
  have hgain := gain_eq ht' (show X*Y ∣ A*B by rw [hab]; exact dvd_mul_right ..)
  rw [← heq,lmul hP (mass_pos ..)] at hgain
  have hg : 0 < Nat.gcd (X*Y) T := Nat.gcd_pos_of_pos_left _ hxy
  have eq : G * radical (A*B) = radical (X*Y) * radical (U*V) := by
    rw [hab]
    exact Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul _ _ id
  have h := congrArg L eq
  rw [lmul (rad_pos hg) (rad_pos ht'),lmul (rad_pos hxy) (rad_pos huv)] at h
  have hr : L G = L (radical (U*V)) - gain A B X Y := by unfold gain; linarith only [h]
  change 100 * (L (U*V) + 2*L H - 2*L G - 6*L P) < L H
  linarith only [h₁₁,h₃,h₄,h₅,h₇,h₈,h₉,h₁₀,h₂,hbound,hv',hx',hl,hp,hgain,hr]

theorem thin_residual {A B X Y H : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/20000) : ℝ) ≤ L X) (hl : 50000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 20000) :
    let T := (Y*H+1)*(X*H+1)
    let G := radical (Nat.gcd (X*Y) T)
    ∃ P R D : ℕ, 0 < P ∧ 0 < R ∧ 0 < D ∧
      T = G * P^6 * R ∧ H^2 - 1 = G*D ∧ (R*D)^100 < H := by
  intro T G
  let S := X*Y
  let P := ∏ r ∈ outside (S*T) S \ light (S*T) S 5, r
  have ht' : 0 < T := by unfold T; positivity
  have hs : 0 < S := Nat.mul_pos (by omega) hy
  obtain ⟨R,hR⟩ := high_part ht' hs
  change T = G * P^6 * R at hR
  obtain ⟨D,hD⟩ := (rad_dvd _).trans (shared (H:=H) hx)
  change H^2-1 = G*D at hD
  have hh' : 0 < H^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hh (by decide))
  have hg : 0 < G := rad_pos (Nat.gcd_pos_of_pos_left _ hs)
  have hd := Nat.pos_of_mul_pos_left (show 0 < G*D by omega)
  have h₀ : 0 < G*P^6*R := by omega
  have hr := Nat.pos_of_mul_pos_left h₀
  have hp : 0 < P := by
    by_contra! hn
    rw [show P=0 by omega] at h₀
    simp at h₀
  refine ⟨P,R,D,hp,hr,hd,hR,hD,?_⟩
  have h := thin hx hy hh ha hb ht hl hm
  dsimp only at h
  rw [show A*B=S*T by unfold S T; rw [ha,hb]; ring] at h
  change 100 * (L T + 2*L H - 2*L G - 6*L P) < L H at h
  have h₁ := lmono (Nat.mul_pos hg hd) (show G*D ≤ H^2 by omega)
  rw [lmul hg hd,lpow] at h₁
  rw [hR,lmul (Nat.mul_pos hg (pow_pos hp 6)) hr,lmul hg (pow_pos hp 6),lpow] at h
  by_contra! he
  have h₂ := lmono (by omega : 0 < H) he
  rw [lpow,lmul hr hd] at h₂
  norm_num at h h₁ h₂
  linarith only [h,h₁,h₂]

end A211384ABC
