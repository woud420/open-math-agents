import A211384CompositeMass
import A211384ABCDifference

/-!
# The fourth-power alternative at cubic height

For A=B+1, A=XU, B=YV and X=Y+1, consider the product M of primes
of multiplicity at most three in AB outside XY. At A ≥ X³ a small M
forces U and V to be fourth powers up to small multiplicative factors.
The common radical of X and Y with those parts may be nontrivial.
-/

namespace A211384Composite
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective A211384ABC Finset

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 10000

variable {X Y U V A B S T P R K J D : ℕ}

theorem fourth_part (ht : 0<T) (hs : 0<S) :
    let P := ∏ r ∈ outside (S*T) S \ light (S*T) S 3, r
    P^4 ∣ T := by
  intro P
  let F := outside (S*T) S \ light (S*T) S 3
  have hF (r : ℕ) (hr : r∈F) : r.Prime ∧ 4 ≤ T.factorization r := by
    obtain ⟨hr',hne⟩ := mem_sdiff.mp (mem_sdiff.mp hr).1
    have hp := Nat.prime_of_mem_primeFactors hr'
    have hne' : ¬r ∣ S := fun h => hne (Nat.mem_primeFactors.mpr ⟨hp,h,hs.ne'⟩)
    have hh : 4 ≤ (S*T).factorization r := Nat.lt_of_not_ge fun h =>
      (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,h⟩)
    rw [Nat.factorization_mul hs.ne' ht.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hne',zero_add] at hh
    exact ⟨hp,hh⟩
  unfold P
  rw [← Finset.prod_pow]
  suffices h : ∀ s : Finset ℕ, s ⊆ F → (∏ r ∈ s, r^4) ∣ T from h F (Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro hs'
    have hp := hF a (hs' (mem_insert_self ..))
    have hi : s ⊆ F := (subset_insert ..).trans hs'
    have hc' : a.Coprime (∏ r ∈ s, r^4) :=
      Nat.Coprime.prod_right fun r hr =>
        ((Nat.coprime_primes hp.1 (hF r (hi hr)).1).mpr
          (show a ≠ r from fun he => ha (he.symm ▸ hr))).pow_right 4
    rw [prod_insert ha]
    exact (hc'.pow_left 4).mul_dvd_of_dvd_of_dvd
      (Nat.pow_dvd_of_le_of_pow_dvd hp.2 (Nat.ordProj_dvd ..)) (ih hi)

theorem fourth_split (hu : 0<U) (hv : 0<V) (hc : U.Coprime V)
    (he : U*V=P^4*R) :
    ∃ i j u v : ℕ, 0 < i ∧ 0 < j ∧ 0 < u ∧ 0 < v ∧ U=i^4*u ∧ V=j^4*v ∧ R=u*v := by
  have hp : 0<P := Nat.pos_of_ne_zero (fun h =>
    (Nat.mul_pos hu hv).ne' (by simp [he,h]))
  have h := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr
    (show P∣U*V by rw [he]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
  let i := P.gcd U
  let j := P.gcd V
  have hi : 0 < i := Nat.gcd_pos_of_pos_left _ hp
  have hj : 0 < j := Nat.gcd_pos_of_pos_left _ hp
  have h₁ : i^4*j^4 ∣ U*V := by rw [←mul_pow,show i*j=P from h,he];exact dvd_mul_right ..
  have h₂ : i^4 ∣ U :=
    ((hc.of_dvd_left (Nat.gcd_dvd_right P U)).pow_left 4).dvd_of_dvd_mul_right
      ((dvd_mul_right ..).trans h₁)
  have h₃ : j^4 ∣ V :=
    ((hc.symm.of_dvd_left (Nat.gcd_dvd_right P V)).pow_left 4).dvd_of_dvd_mul_left
      ((dvd_mul_left ..).trans h₁)
  obtain ⟨u,hU⟩ := h₂
  obtain ⟨v,hV⟩ := h₃
  refine ⟨i,j,u,v,hi,hj,Nat.pos_of_mul_pos_left (show 0 < i^4*u by rwa [←hU]),
    Nat.pos_of_mul_pos_left (show 0 < j^4*v by rwa [←hV]),hU,hV,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp 4)
  rw [←he,hU,hV,←show i*j=P from h]
  ring

theorem fourth_case (hx : X=Y+1) (hy : 0<Y) (ha : A=X*U) (hb : B=Y*V)
    (he : A=B+1) (hs : X^3≤A)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L A)
    (hm : mass (A*B) (X*Y) 3 ^ 1000 ≤ A) :
    A^99 < X^300 ∧ L X < (101:ℝ)/100 * L (radical X) ∧
    ∃ i j u v : ℕ, 0 < i ∧ 0 < j ∧ 0 < u ∧ 0 < v ∧ U=i^4*u ∧ V=j^4*v ∧ (u*v)^40 < X := by
  have hX : 0<X := by omega
  have hA : 0<A := by omega
  have hB : 0<B := by
    have := (one_lt_pow₀ (by omega : 1<X) (by decide : 3≠0)).trans_le hs
    omega
  have hu := Nat.pos_of_mul_pos_left (show 0<X*U by rwa [←ha])
  have hv := Nat.pos_of_mul_pos_left (show 0<Y*V by rwa [←hb])
  have hc : U.Coprime V := by
    have h : A.Coprime B := by
      rw [he,Nat.coprime_self_add_left];exact Nat.coprime_one_left _
    exact (h.of_dvd_left (by rw [ha];exact dvd_mul_left ..)).of_dvd_right
      (by rw [hb];exact dvd_mul_left ..)
  have hab : A*B=X*Y*(U*V) := by rw [ha,hb]; ring
  have hxy := Nat.mul_pos hX hy
  have huv := Nat.mul_pos hu hv
  have h₀ := log_radical_bound (1/1000) (by norm_num) (by norm_num)
    B 1 A hB (by decide) he.symm (by simp) ht
  rw [mul_one,mul_comm B A] at h₀
  change (1-1/1000)*L A < L (radical (A*B)) at h₀
  have h₁ := lmono (pow_pos (mass_pos ..) 1000) hm
  have h₂ := lmono (pow_pos hX 3) hs
  rw [lpow] at h₁ h₂
  norm_num at h₁ h₂
  let P := ∏ r ∈ outside (A*B) (X*Y) \ light (A*B) (X*Y) 3, r
  have hp : 0<P := prod_pos fun _ hr =>
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_sdiff.mp hr).1).1).pos
  have h₃ : P*mass (A*B) (X*Y) 3*radical (X*Y)=radical (A*B) := by
    have hsub : light (A*B) (X*Y) 3 ⊆ outside (A*B) (X*Y) := filter_subset _ _
    rw [show P*mass (A*B) (X*Y) 3=∏ r∈outside (A*B) (X*Y),r by
      exact prod_sdiff (f:=id) hsub]
    exact prod_sdiff (f:=id)
      (Nat.primeFactors_mono (show X*Y∣A*B by rw [hab]; exact dvd_mul_right ..)
        (Nat.mul_pos hA hB).ne')
  have h₄ := congrArg L h₃
  rw [lmul (Nat.mul_pos hp (mass_pos ..)) (rad_pos hxy),lmul hp (mass_pos ..)] at h₄
  have h₅ : P^4∣U*V := by unfold P;rw [hab];exact fourth_part huv hxy
  obtain ⟨R,hR⟩ := h₅
  have hr := Nat.pos_of_mul_pos_left (show 0<P^4*R by rwa [←hR])
  have h₆ := congrArg L hab
  rw [lmul hA hB,lmul hxy huv,lmul hX hy,hR,lmul (pow_pos hp _) hr,lpow] at h₆
  norm_num at h₆
  have h₇ := rad_mul hX hy
  have h₈ := rad_le hX
  have h₉ := rad_le hy
  have h₁₀ := lmono hy (show Y≤X by omega)
  have h₁₁ := lmono hB (show B≤A by omega)
  have h₁₂ : 0 ≤ L R := Real.log_nonneg (by exact_mod_cast hr)
  have h₁₃ := lpos (show 1<X by omega)
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have h₁₄ := lmono (pow_pos hX 300) h
    rw [lpow,lpow] at h₁₄
    norm_num at h₁₄
    linarith only [h₀,h₁,h₂,h₄,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄]
  · linarith only [h₀,h₁,h₂,h₄,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃]
  obtain ⟨i,j,u,v,hi,hj,hu',hv',hU,hV,hR'⟩ := fourth_split hu hv hc hR
  refine ⟨i,j,u,v,hi,hj,hu',hv',hU,hV,?_⟩
  rw [←hR']
  by_contra! h
  have h₁₄ := lmono hX h
  rw [lpow] at h₁₄
  norm_num at h₁₄
  linarith only [h₀,h₁,h₂,h₄,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄]

end A211384Composite

#print axioms A211384Composite.fourth_case
