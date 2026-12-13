import A211384ABCResidual
import A211384SixthSplit

/-!
# Small coefficients and a uniform scale for the sixth power

A tighter effective abc estimate keeps the residual term and the two
ratios X/H³ and H³/X below the same small power of H. This supplies the
size assumptions for a binary cubic argument about nearby divisors.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Finset

set_option maxHeartbeats 3500000
set_option exponentiation.threshold 6000

private theorem fine {A B X Y H : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/10000000000000) : ℝ) ≤ L X) (hl : 25000000000000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 10000000000000) :
    let T := (Y*H+1)*(X*H+1)
    let G := radical (Nat.gcd (X*Y) T)
    let P := ∏ r ∈ outside (A*B) (X*Y) \ light (A*B) (X*Y) 5, r
    1000000000 * (L T + 2*L H - 2*L G - 6*L P) < L H ∧
      2999999999*L H < 1000000000*L X ∧ 1000000000*L X < 3000000001*L H := by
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
  have h₁ := log_radical_bound (1/10000000000000) (by norm_num) (by norm_num) B 1 A
    hB (by decide) (by rw [ha,hb,hx]; ring) (by simp) (ht.trans hxA)
  rw [mul_one,mul_comm B A] at h₁
  change (1-1/10000000000000)*L A < L (radical (A*B)) at h₁
  have h₂ := log_radical_bound (1/10000000000000) (by norm_num) (by norm_num) U H V
    hu hH (by rw [hU,hV,hx]; ring)
    (by rw [hU,Nat.coprime_mul_right_add_left]; exact Nat.coprime_one_left _)
    (ht.trans (lmono hX hXV))
  rw [mul_right_comm U H V] at h₂
  change (1-1/10000000000000)*L V < L (radical (U*V*H)) at h₂
  have h₃ : (1-1/10000000000000)*L A < gain A B X Y + 2*L X := by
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
  have h₁₁ := lmono (pow_pos (mass_pos ..) 10000000000000) (not_lt.mp hm)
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
  change 1000000000 * (L (U*V) + 2*L H - 2*L G - 6*L P) < L H ∧ _
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [h₁₁,h₃,h₄,h₅,h₇,h₈,h₉,h₁₀,h₂,hbound,hv',hx',hl,hp,hgain,hr]

theorem fine_residual {A B X Y H : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/10000000000000) : ℝ) ≤ L X) (hl : 25000000000000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 10000000000000) :
    let T := (Y*H+1)*(X*H+1)
    let G := radical (Nat.gcd (X*Y) T)
    let P := ∏ r ∈ outside (A*B) (X*Y) \ light (A*B) (X*Y) 5, r
    ∃ R D : ℕ, 0 < P ∧ 0 < R ∧ 0 < D ∧
      T = G * P^6 * R ∧ H^2 - 1 = G*D ∧ (R*D)^1000000000 < H := by
  intro T G
  rw [show A*B=X*Y*T by unfold T;rw [ha,hb];ring]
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
  refine ⟨R,D,hp,hr,hd,hR,hD,?_⟩
  have h := fine hx hy hh ha hb ht hl hm
  dsimp only at h
  rw [show A*B=S*T by unfold S T; rw [ha,hb]; ring] at h
  replace h := h.1
  change 1000000000 * (L T + 2*L H - 2*L G - 6*L P) < L H at h
  have h₁ := lmono (Nat.mul_pos hg hd) (show G*D ≤ H^2 by omega)
  rw [lmul hg hd,lpow] at h₁
  rw [hR,lmul (Nat.mul_pos hg (pow_pos hp 6)) hr,lmul hg (pow_pos hp 6),lpow] at h
  by_contra! he
  have h₂ := lmono (by omega : 0 < H) he
  rw [lpow,lmul hr hd] at h₂
  norm_num at h h₁ h₂
  linarith only [h,h₁,h₂]

set_option exponentiation.threshold 1000000000 in
private theorem smaller_exponent (d : ℕ) (hd : 0<d) : d^100000000 ≤ d^1000000000 :=
  Nat.pow_le_pow_right hd (by decide)

private theorem common_scale {X H D m : ℕ} (hh : 1<H) (hx : 0<X)
    (hd : 0<D) (hd' : D^1000000000<H) (hl : 25000000000000*L 2≤L X)
    (h₁ : 2999999999*L H<1000000000*L X) (h₂ : 1000000000*L X<3000000001*L H) (hm : m^100000000≤H) :
    ∃ N : ℕ, 128≤N ∧ N^100000000≤H ∧ D≤N ∧ m≤N ∧ X≤N*H^3 ∧ H^3≤N*X := by
  have hH : 0<H := by omega
  have hp := lpos (by decide : 1<(2:ℕ))
  have h₃ : ∀ P Q : ℕ, 0<Q → 100000000*(L 2+L P-L Q)≤L H → (P/Q+1)^100000000≤H := by
    intro P Q hQ h₅
    by_cases ht : P/Q=0
    · simpa [ht] using hh.le
    have h₄ : 0<P := by
      by_contra! he
      simp [show P=0 by omega] at ht
    have h₆ : (P/Q+1)*Q≤2*P := by
      apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self P Q))
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (show P/Q+1≤2*(P/Q) by omega)
    have h₇ := lmono (Nat.mul_pos (Nat.succ_pos _) hQ) h₆
    rw [lmul (by positivity) hQ,lmul (by decide) h₄] at h₇
    by_contra! he
    have h₈ : L H<L ((P/Q+1)^100000000) := by
      exact Real.log_lt_log (by positivity) (by exact_mod_cast he)
    rw [lpow] at h₈
    norm_num at h₈
    linarith only [h₇,h₈,h₅]
  have h₄ := h₃ X (H^3) (by positivity) (by
    rw [lpow];norm_num;linarith only [hl,h₂,hp])
  have h₅ := h₃ (H^3) X hx (by
    rw [lpow];norm_num;linarith only [hl,h₁,h₂,hp])
  have h₆ : (128:ℕ)^100000000≤H := by
    by_contra! h
    have h₇ := lmono hH h.le
    rw [show (128:ℕ)=2^7 by decide,←pow_mul,lpow] at h₇
    norm_num at h₇
    linarith only [h₇,hl,h₂,hp]
  have h₇ : D^100000000≤H := by
    apply le_trans _ hd'.le
    exact smaller_exponent D hd
  let N := max 128 (max D (max m (max (X/H^3+1) (H^3/X+1))))
  refine ⟨N,by unfold N;omega,?_,by unfold N;omega,by unfold N;omega,?_,?_⟩
  · have h : N=128 ∨ N=D ∨ N=m ∨ N=X/H^3+1 ∨ N=H^3/X+1 := by unfold N;omega
    rcases h with h|h|h|h|h <;> rw [h]
    · exact h₆
    · exact h₇
    · exact hm
    · exact h₄
    · exact h₅
  · apply (Nat.lt_mul_div_succ X (pow_pos hH 3)).le.trans
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (by unfold N;omega)
  apply (Nat.lt_mul_div_succ (H^3) hx).le.trans
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (by unfold N;omega)


theorem fine_scale {A B X Y H m : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/10000000000000) : ℝ) ≤ L X) (hl : 25000000000000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 10000000000000) (hs : m^100000000 ≤ H) :
    ∃ N D K Z J C : ℕ, 100≤N ∧ N^100000000≤H ∧ m≤N ∧
      H^3≤N*X ∧ X≤N*H^3 ∧ 0<D ∧ D≤N ∧ 0<K ∧ K≤N ∧
      H^2-1 ∣ D*(H*(X+Y)+1) ∧ D*(X*H+1)=(H+1)*K*Z^6 ∧
      J≤N ∧ D*(Y*H+1)=(H-1)*J*C^6 := by
  let T := (Y*H+1)*(X*H+1)
  let G := radical (Nat.gcd (X*Y) T)
  let P := ∏ r ∈ outside (A*B) (X*Y) \ light (A*B) (X*Y) 5, r
  obtain ⟨R,D,_,hr,hd,hT,hG,hs'⟩ := fine_residual hx hy hh ha hb ht hl hm
  obtain ⟨_,h₁,h₂⟩ := fine hx hy hh ha hb ht hl hm
  have hg₁ : G ∣ X*Y := (rad_dvd _).trans (Nat.gcd_dvd_left ..)
  have hg₂ : G ∣ T := (rad_dvd _).trans (Nat.gcd_dvd_right ..)
  obtain ⟨J,K,C,Z,hj,hk,_,_,hjk,_,hc,hz⟩ := A211384Sixth.split hx hh hg₁ hT hG
  obtain ⟨N,hn,hn',hrd,hsm,hx₁,hx₂⟩ := common_scale hh (by omega : 0<X)
    (Nat.mul_pos hr hd) hs' hl h₁ h₂ hs
  have hd' := (Nat.le_mul_of_pos_left D hr).trans hrd
  have hk' : K ≤ N := (Nat.le_mul_of_pos_left K hj).trans (hjk ▸ hrd)
  have hj' : J ≤ N := (Nat.le_mul_of_pos_right J hk).trans (hjk ▸ hrd)
  refine ⟨N,D,K,Z,J,C,by omega,hn',hsm,hx₂,hx₁,hd,hd',hk,hk',?_,hz,hj',hc⟩
  have h₃ : G ∣ H*(X+Y)+1 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hg₁ (H^2))).mp
    rw [show X*Y*H^2+(H*(X+Y)+1)=T by unfold T;ring]
    exact hg₂
  rw [hG,mul_comm _ D]
  exact Nat.mul_dvd_mul dvd_rfl h₃

#print axioms fine_scale
end A211384ABC
