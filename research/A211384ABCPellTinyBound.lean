import A211384ABCPellTinySquare

/-!
# A size bound for the small quotient

With coefficients of height M, a sufficiently large w makes the
remainder smaller than the gap to the next square. Its coefficients
must then vanish separately.
-/

namespace A211384ABC.Tiny

set_option maxHeartbeats 2400000

variable {R a b c j D M w U K : ℤ}

private theorem prod {x y X Y : ℤ} (hx : |x|≤X) (hy : |y|≤Y) :
    |x*y|≤X*Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem sum {x y X Y : ℤ} (hx : |x|≤X) (hy : |y|≤Y) :
    |x+y|≤X+Y := (abs_add_le ..).trans (add_le_add hx hy)

private theorem diff {x y X Y : ℤ} (hx : |x|≤X) (hy : |y|≤Y) :
    |x-y|≤X+Y := (abs_sub ..).trans (add_le_add hx hy)

private theorem pw {x X : ℤ} (hx : |x|≤X) (n : ℕ) : |x^n|≤X^n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx _

private theorem num (n : ℕ) : |(n:ℤ)|≤(n:ℤ) := by rw [abs_of_nonneg (by omega)]

private theorem coeff_bounds (hM : 65536 ≤ M)
    (hR : |R|≤M) (ha : |a|≤M) (hb : |b|≤M) (hc : |c|≤M) (hj : |j|≤M) :
    |p₃ R a b c j|≤M^8 ∧ |p₂ R a b c j|≤M^8 ∧
      |p₁ R a b c j|≤M^8 ∧ |p₀ R a b c j|≤M^8 := by
  obtain ⟨m,hm,rfl⟩ : ∃ m : ℤ, 0≤m ∧ M=m+65536 := ⟨M-65536,by omega,by omega⟩
  unfold p₃ p₂ p₁ p₀
  refine ⟨
    (diff (sum (diff (diff (diff (diff (sum (prod (show |(-7:ℤ)|≤7 by decide) (pw hj 2)) (prod (sum (sum (prod
      (prod (num 20) hR) ha) (prod (num 12) ha)) (prod (num 10) hb)) hj)) (prod (prod (prod (num 12) hR) ha) hb))
      (prod (prod (num 12) hR) (pw ha 2))) (prod (prod (num 8) (pw hR 2)) (pw ha 2))) (prod (prod (num 8) ha) hb))
      (prod (prod (num 4) ha) hc)) (prod (num 4) (pw hb 2))).trans ?_,
    (diff (diff (diff (diff (diff (diff (diff (sum (sum (prod (show |(-7:ℤ)|≤7 by decide) (pw hj 3)) (prod (diff
      (sum (prod (prod (num 30) hR) ha) (prod (num 16) ha)) (prod (num 6) hb)) (pw hj 2))) (prod (sum (sum (sum
      (diff (diff (prod (prod (prod (num 24) hR) ha) hb) (prod (prod (num 36) hR) (pw ha 2))) (prod (prod (num 32)
      (pw hR 2)) (pw ha 2))) (prod (prod (num 16) ha) hb)) (prod (prod (num 12) ha) hc)) (prod (num 18) (pw hb
      2))) hj)) (prod (prod (prod (num 24) hR) ha) (pw hb 2))) (prod (prod (prod (num 24) hR) (pw ha 2)) hb))
      (prod (prod (prod (num 24) hR) (pw ha 2)) hc)) (prod (prod (prod (num 16) (pw hR 2)) (pw ha 2)) hb)) (prod
      (prod (num 16) ha) (pw hb 2))) (prod (prod (num 16) (pw ha 2)) hc)) (prod (num 8) (pw hb 3))).trans
      ?_,
    (diff (sum (diff (sum (sum (diff (sum (diff (diff (diff (sum (sum (diff (diff (diff (diff (diff (sum (diff
      (diff (sum (diff (prod (prod (prod (prod (num 2) hR) ha) hb) (pw hj 2)) (prod (prod (prod (prod (num 8) hR)
      ha) (pw hb 2)) hj)) (prod (prod (prod (num 22) hR) ha) (pw hj 3))) (prod (prod (prod (prod (num 48) hR) (pw
      ha 2)) hb) hc)) (prod (prod (prod (prod (num 16) hR) (pw ha 2)) hb) hj)) (prod (prod (prod (prod (num 32)
      hR) (pw ha 2)) hc) hj)) (prod (prod (prod (num 44) hR) (pw ha 2)) (pw hj 2))) (prod (prod (prod (num 24) hR)
      (pw ha 3)) hc)) (prod (prod (prod (prod (num 24) (pw hR 2)) (pw ha 2)) hb) hj)) (prod (prod (prod (num 24)
      (pw hR 2)) (pw ha 2)) (pw hj 2))) (prod (prod (prod (num 16) (pw hR 2)) (pw ha 3)) hc)) (prod (prod (prod
      (num 8) (pw hR 2)) (pw ha 3)) hj)) (prod (prod (prod (prod (num 28) ha) hb) hc) hj)) (prod (prod (prod (num
      8) ha) hb) (pw hj 2))) (prod (prod (prod (num 16) ha) (pw hb 2)) hc)) (prod (prod (prod (num 10) ha) hc) (pw
      hj 2))) (prod (prod (num 18) ha) (pw hj 3))) (prod (prod (prod (num 32) (pw ha 2)) hb) hc)) (prod (prod
      (prod (num 16) (pw ha 2)) hc) hj)) (prod (prod (num 8) (pw ha 2)) (pw hc 2))) (prod (prod (num 16) (pw ha
      2)) (pw hj 2))) (prod (prod (num 4) hb) (pw hj 3))) (prod (num 5) (pw hj 4))).trans
      ?_,
    (diff (diff (sum (diff (diff (sum (diff (sum (diff (sum (diff (diff (sum (diff (diff (diff (sum (sum (diff
      (sum (prod (prod (prod (prod (show |(-96:ℤ)|≤96 by decide) hR) ha) hb) (pw hj 3)) (prod (prod (prod (num
      120) hR) ha) (pw hj 4))) (prod (prod (prod (prod (prod (num 64) hR) (pw ha 2)) hb) hc) hj)) (prod (prod
      (prod (prod (num 32) hR) (pw ha 2)) hb) (pw hj 2))) (prod (prod (prod (prod (num 80) hR) (pw ha 2)) hc) (pw
      hj 2))) (prod (prod (prod (num 232) hR) (pw ha 2)) (pw hj 3))) (prod (prod (prod (prod (num 128) hR) (pw ha
      3)) hc) hj)) (prod (prod (prod (num 192) hR) (pw ha 3)) (pw hc 2))) (prod (prod (prod (num 64) hR) (pw ha
      3)) (pw hj 2))) (prod (prod (prod (num 144) (pw hR 2)) (pw ha 2)) (pw hj 3))) (prod (prod (prod (prod (num
      192) (pw hR 2)) (pw ha 3)) hc) hj)) (prod (prod (prod (num 96) (pw hR 2)) (pw ha 3)) (pw hj 2))) (prod (prod
      (prod (num 64) ha) hb) (pw hj 3))) (prod (prod (num 80) ha) (pw hj 4))) (prod (prod (prod (num 64) (pw ha
      2)) hb) (pw hc 2))) (prod (prod (prod (num 80) (pw ha 2)) (pw hc 2)) hj)) (prod (prod (num 64) (pw ha 2))
      (pw hj 3))) (prod (prod (num 128) (pw ha 3)) (pw hc 2))) (prod (prod (num 40) hb) (pw hj 4))) (prod (prod
      (num 16) (pw hb 2)) (pw hj 3))) (prod (num 25) (pw hj 5))).trans ?_⟩
  all_goals
    rw [← sub_nonneg]
    ring_nf
    positivity

private theorem gap {A W : ℤ} (ha : 0 < A) (h : |A^2-W^2| < A) : A^2-W^2=0 := by
  rw [←sq_abs W] at h ⊢
  rcases lt_trichotomy A |W| with ht|ht|ht
  · have := pow_le_pow_left₀ (by omega : 0≤A+1) (show A+1≤|W| by omega) 2
    nlinarith only [this, ha, (abs_lt.mp h).1]
  · rw [ht, sub_self]
  have := pow_le_pow_left₀ (abs_nonneg _) (show |W|≤A-1 by omega) 2
  nlinarith only [this, show 1≤A by omega, (abs_lt.mp h).2]

private theorem vanish {P Q R S : ℤ} (hw : 1≤w)
    (hq : |Q|<w) (hr : |R|<w) (hs : |S|<w)
    (he : P*w^3+Q*w^2+R*w+S=0) : P=0 ∧ Q=0 ∧ R=0 ∧ S=0 := by
  have aux : ∀ a b : ℤ, |b|<w → a*w+b=0 → a=0 := by
    intro a b hb h
    by_contra ha
    have h₀ := mul_le_mul_of_nonneg_right (show 1≤|a| by
      have := abs_pos.mpr ha; omega) (by omega : 0≤w)
    rw [one_mul,← abs_of_pos (by omega : 0<w)] at h₀
    rw [← abs_mul,show a*w= -b by omega,abs_neg,abs_of_pos (by omega : 0<w)] at h₀
    omega
  have h₁ := aux ((P*w+Q)*w+R) S hs (by linear_combination he)
  have h₂ := aux (P*w+Q) R hr h₁
  have h₃ := aux P Q hq h₂
  rw [h₃,zero_mul,zero_add] at h₂
  refine ⟨h₃,h₂,?_,?_⟩
  · rw [h₃,h₂] at h₁
    simpa using h₁
  rw [h₃,h₂] at h₁ he
  simp at h₁
  simpa [h₁] using he

private theorem residual {P Q R S W A : ℤ}
    (hM : 65536≤M) (hw : M^25<w) (hk : w^2≤M*K) (hu : K^2≤A)
    (hp : |P|≤M^12) (hq : |Q|≤M^12) (hr : |R|≤M^12) (hs : |S|≤M^12)
    (hj : |j|≤M) (hD : |D|≤M) (hj' : j≠0) (hD' : D≠0)
    (he : A^2-W^2=j^3*D^5*(P*w^3+Q*w^2+R*w+S)) :
    P=0 ∧ Q=0 ∧ R=0 ∧ S=0 := by
  have hm : 1≤M := by omega
  have hw₀ : 1≤w := (one_le_pow₀ hm).trans hw.le
  have hw₁ : w≤w^3 := le_self_pow₀ hw₀ (by decide)
  have hw₂ : w^2≤w^3 := pow_le_pow_right₀ hw₀ (by decide)
  have hw₃ : |w^3|≤w^3 := by rw [abs_of_nonneg (by positivity)]
  have hw₄ : |w^2|≤w^3 := by rw [abs_of_nonneg (by positivity)]; exact hw₂
  have hw₅ : |w|≤w^3 := by rw [abs_of_nonneg (by positivity)]; exact hw₁
  have h₀ := prod (prod (pw hj 3) (pw hD 5))
    (sum (sum (sum (prod hp hw₃) (prod hq hw₄)) (prod hr hw₅))
      (hs.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw₀ : 1≤w^3))))
  rw [← he] at h₀
  have h₁ : 4*M^22<w := calc
    4*M^22 ≤ M^3*M^22 := mul_le_mul_of_nonneg_right
      (show 4≤M^3 from (show 4≤M by omega).trans (le_self_pow₀ hm (by decide))) (by positivity)
    _ = M^25 := by ring
    _ < w := hw
  have h₂ : |A^2-W^2|<A := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0≤M^2)
    calc
      _ ≤ M^2*_ := mul_le_mul_of_nonneg_left h₀ (by positivity)
      _ = 4*M^22*w^3 := by ring
      _ < w*w^3 := mul_lt_mul_of_pos_right h₁ (by positivity)
      _ = (w^2)^2 := by ring
      _ ≤ (M*K)^2 := pow_le_pow_left₀ (by positivity) hk _
      _ = M^2*K^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  have h₃ := gap ((abs_nonneg _).trans_lt h₂) h₂
  have h₄ : M^12<w := (pow_le_pow_right₀ hm (by decide : 12≤25)).trans_lt hw
  apply vanish hw₀ (hq.trans_lt h₄) (hr.trans_lt h₄) (hs.trans_lt h₄)
  exact (mul_eq_zero.mp (he.symm.trans h₃)).resolve_left
    (mul_ne_zero (pow_ne_zero _ hj') (pow_ne_zero _ hD'))

theorem all_zero (hM : 65536≤M) (hw : M^25<w) (hk : w^2≤M*K) (hu : K^2≤U)
    (hR : |R|≤M) (ha : |a|≤M) (hb : |b|≤M) (hc : |c|≤M)
    (hj : |j|≤M) (hD : |D|≤M) (hj' : j≠0) (hD' : 0<D) (ha' : a≠0)
    (hk' : j*D^2*K=a*w^2+b*D*w+c*D^2)
    (hu' : U^2=D^2*(2*K^2+2*K*R-R)^2-4*D*w*(2*K^3-2*K^2+R)+4*w^2) :
    p₃ R a b c j=0 ∧ p₂ R a b c j=0 ∧ p₁ R a b c j=0 ∧ p₀ R a b c j=0 := by
  have hm : 1≤M := by omega
  obtain ⟨W,hW⟩ := expansion_square hk' rfl rfl hu'
  have h₀ : K^2≤4*a^2*j^2*D^3*U :=
    hu.trans (le_mul_of_one_le_left ((sq_nonneg _).trans hu)
      (show 1≤4*a^2*j^2*D^3 by
        have ha₀ : 0<a^2 := sq_pos_of_ne_zero ha'
        have hj₀ : 0<j^2 := sq_pos_of_ne_zero hj'
        have : 0<4*a^2*j^2*D^3 := by positivity
        omega))
  obtain ⟨h₃,h₂,h₁,h₀'⟩ := coeff_bounds hM hR ha hb hc hj
  have h₄ : 16*M^11 ≤ M^12 := by
    rw [show M^12=M*M^11 by ring]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have hp : |16*a^3*p₃ R a b c j|≤M^12 :=
    (prod (prod (num 16) (pw ha 3)) h₃).trans (by norm_num; linarith only [h₄])
  have hq : |8*a^2*D*p₂ R a b c j|≤M^12 :=
    (prod (prod (prod (num 8) (pw ha 2)) hD) h₂).trans (by
      norm_num; linarith only [h₄,show 0≤M^11 by positivity])
  have hr : |8*a*D^2*p₁ R a b c j|≤M^12 :=
    (prod (prod (prod (num 8) ha) (pw hD 2)) h₁).trans (by
      norm_num; linarith only [h₄,show 0≤M^11 by positivity])
  have hs : |D^3*p₀ R a b c j|≤M^12 :=
    (prod (pw hD 3) h₀').trans (by linarith only [h₄,show 0≤M^11 by positivity])
  have h := residual hM hw hk h₀ hp hq hr hs hj hD hj' hD'.ne' hW
  exact ⟨(mul_eq_zero.mp h.1).resolve_left (by positivity),
    (mul_eq_zero.mp h.2.1).resolve_left (by positivity),
    (mul_eq_zero.mp h.2.2.1).resolve_left (by positivity),
    (mul_eq_zero.mp h.2.2.2).resolve_left (by positivity)⟩

theorem leading (hM : 65536≤M) (hw : M^25<w) (hk : w^2≤M*K) (hu : K^2≤U)
    (hR : |R|≤M) (ha : |a|≤M) (hb : |b|≤M) (hc : |c|≤M)
    (hj : |j|≤M) (hD : |D|≤M) (hj' : j≠0) (hD' : 0<D) (ha' : a≠0)
    (hk' : j*D^2*K=a*w^2+b*D*w+c*D^2)
    (hu' : U^2=D^2*(2*K^2+2*K*R-R)^2-4*D*w*(2*K^3-2*K^2+R)+4*w^2) :
    p₃ R a b c j=0 ∧ p₂ R a b c j=0 := by
  obtain ⟨h₁,h₂,_⟩ := all_zero hM hw hk hu hR ha hb hc hj hD hj' hD' ha' hk' hu'
  exact ⟨h₁,h₂⟩

end A211384ABC.Tiny

#print axioms A211384ABC.Tiny.leading
