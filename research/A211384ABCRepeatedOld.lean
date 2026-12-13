import A211384ABCRepeatedPair

/-!
# Exact multiplicity of the old repetitions

The shared primes divide both Y and H+1. They appear in each of Y
and V, so only the excess of one of these can push their total order
above two. Both contributions are controlled by the small-mass bounds.
-/

namespace A211384ABC
open A211384Bridge Filter Finset OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000000000000

def repeatedSecond (T Y H z : ℕ) :=
  ∏ r ∈ Y.primeFactors.filter (fun r => r ∣ H+1 ∧ r^2 ∣ z ∧ T.factorization r = 2), r

theorem repeatedSecond_pos (T Y H z : ℕ) : 0<repeatedSecond T Y H z :=
  prod_pos fun _ hr => (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).pos

private theorem extra_old {Y H X A B r : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (hp : r.Prime) (hd : r ∣ Y) (hd' : r ∣ H+1) (ht : (A*B).factorization r ≠ 2) :
    r ∣ excess Y ∨ r ∣ excess (X*H+1) := by
  have hv : 0<X*H+1 := Nat.succ_pos _
  have hV : r ∣ X*H+1 := by
    rw [hx,add_mul,one_mul,add_assoc]
    exact dvd_add (dvd_mul_of_dvd_left hd _) hd'
  have hA : ¬r ∣ A := by
    intro h
    rw [ha,hx] at h
    apply hp.not_dvd_one
    rcases hp.dvd_mul.mp h with h|h
    · exact (Nat.dvd_add_right hd).mp h
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hd H)).mp h
  have hy₁ := (hp.dvd_iff_one_le_factorization hy.ne').mp hd
  have hv₁ := (hp.dvd_iff_one_le_factorization hv.ne').mp hV
  have ha₀ : 0<A := by rw [ha,hx];positivity
  rw [hb,Nat.factorization_mul ha₀.ne' (Nat.mul_pos hy hv).ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hA,Nat.factorization_mul hy.ne' hv.ne',
    Finsupp.add_apply] at ht
  rw [excess_iff hp,excess_iff hp,hp.pow_dvd_iff_le_factorization hy.ne',
    hp.pow_dvd_iff_le_factorization hv.ne']
  omega

private theorem second_bound {A B X Y H z : ℕ} (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/10000000000000) : ℝ) ≤ L X)
    (hl : 25000000000000*L 2≤L X) (hm : ¬A < mass (A*B) (X*Y) 5 ^ 10000000000000) :
    L (sharedRepeat Y H z) ≤ L (repeatedSecond (A*B) Y H z) +
      (L Y - L (radical Y)) + L H/100000000 := by
  let J := Y.primeFactors.filter (fun r => r ∣ H+1 ∧ r^2 ∣ z)
  let S := J.filter (fun r => (A*B).factorization r ≠ 2)
  let Q := ∏ r ∈ S, r
  have he : repeatedSecond (A*B) Y H z * Q = sharedRepeat Y H z := by
    rw [sharedRepeat_eq hy]
    unfold repeatedSecond Q S
    convert prod_filter_mul_prod_filter_not J (fun r => (A*B).factorization r = 2) id using 3
    simp [J,Finset.filter_filter,and_assoc]
    all_goals rfl
  obtain ⟨R,hr,hr',hrd⟩ := upper_excess hx hy hh ha hb ht hl hm (Nat.succ_pos _) dvd_rfl
  have hq : 0<Q := Finset.prod_pos fun r h =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp h).1).1).pos
  have hd : Q ∣ excess Y * R^8 := by
    apply dvd_trans _ (rad_dvd _)
    apply Finset.prod_dvd_prod_of_subset
    intro r h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨h₃,h₄,_⟩ := mem_filter.mp h₁
    obtain ⟨hp,hy₀,_⟩ := Nat.mem_primeFactors.mp h₃
    refine Nat.mem_primeFactors.mpr ⟨hp,?_,(Nat.mul_pos (excess_pos hy) (pow_pos hr 8)).ne'⟩
    rcases extra_old hx hy ha hb hp hy₀ h₄ h₂ with h|h
    · exact dvd_mul_of_dvd_left h _
    have hco : (repeatedSixth (A*B) (X*Y) (X*H+1)).Coprime (X*Y) := by
      unfold repeatedSixth sixthProduct
      apply Nat.Coprime.prod_left
      intro s hs
      obtain ⟨hs',hn⟩ := mem_sdiff.mp (mem_filter.mp hs).1
      have hp' := Nat.prime_of_mem_primeFactors hs'
      exact hp'.coprime_iff_not_dvd.mpr fun hd =>
        hn (Nat.mem_primeFactors.mpr ⟨hp',hd,(Nat.mul_pos (by omega) hy).ne'⟩)
    have hco' := (hco.symm.of_dvd_left (dvd_mul_of_dvd_right hy₀ X)).pow_right 6
    exact dvd_mul_of_dvd_right (hco'.dvd_of_dvd_mul_left (h.trans hrd)) _
  have h₁ := lmono hq (Nat.le_of_dvd (Nat.mul_pos (excess_pos hy) (pow_pos hr 8)) hd)
  have h₂ := lmono (pow_pos hr _) hr'.le
  have h₃ := lmul (excess_pos hy) (rad_pos hy)
  have h₄ := lmul (repeatedSecond_pos (A*B) Y H z) hq
  rw [lmul (excess_pos hy) (pow_pos hr 8),lpow] at h₁
  rw [lpow] at h₂
  rw [excess_mul] at h₃
  rw [he] at h₄
  norm_num at h₁ h₂
  linarith only [h₁,h₂,h₃,h₄,lpos hh]


private theorem old_pair {A B X Y H E W : ℕ} (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/10000000000000) : ℝ) ≤ L X)
    (ht' : (heightThreshold (1/20000) : ℝ) ≤ L X)
    (hl : 25000000000000*L 2≤L X) (hm : ¬A < mass (A*B) (X*Y) 5 ^ 10000000000000)
    (hs : X < (sharedRepeat Y H E * sharedRepeat Y H W)^50) :
    X < (repeatedSecond (A*B) Y H E * repeatedSecond (A*B) Y H W)^61 := by
  have h₁ := lpos (by decide : 1<(2:ℕ))
  obtain ⟨hyl,hhi,_⟩ := early_loss hx hy hh ha hb ht' (by linarith only [hl,h₁]) fun h =>
    hm (h.trans_le (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  have hx₀ : 0<X := by omega
  have h₂ := loss_mono (Nat.mul_pos hx₀ hy) (dvd_mul_left Y X)
  have h₃ := lmono hx₀ hs.le
  by_contra! h
  have h₄ := lmono (pow_pos (Nat.mul_pos (repeatedSecond_pos ..) (repeatedSecond_pos ..)) _) h
  rw [lpow,lmul (sharedRepeat_pos hy) (sharedRepeat_pos hy)] at h₃
  rw [lpow,lmul (repeatedSecond_pos ..) (repeatedSecond_pos ..)] at h₄
  norm_num at h₃ h₄
  linarith only [h₂,h₃,h₄,hhi,hyl,rad_le (show 0<H by omega),lpos hh,
    second_bound (z:=E) hx hy hh ha hb ht hl hm,second_bound (z:=W) hx hy hh ha hb ht hl hm]

theorem repeated_exact :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, q.Prime → p+1=2*q →
      let X := a p
      let Y := a (p-1)
      let H := (a (p^2)-X)/(X*Y)
      let T := a (p^2)*a (p^2-1)
      let E := a q
      let K := Y/a (q-1)
      let W := a (p+1)/E
      let C := repeatedSixth T (X*Y)
      let D := repeatedSecond T Y H
      a (p^2) < mass T (X*Y) 5 ^ 10000000000000 ∨
        (K^100≤X^27 → X < (C E)^1000) ∧
        (K=W → H < (C E)^1000000000) ∧
        (K≠W → X < (C E * C W)^400 ∨ X < (D E * D W)^61) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [uniform_scale,repeated_split,eventually_ge_atTop 20,
    h.eventually (eventually_ge_atTop (heightThreshold (1/10000000000000) : ℝ)),
    h.eventually (eventually_ge_atTop (heightThreshold (1/20000) : ℝ)),
    h.eventually (eventually_ge_atTop (25000000000000*L 2))]
    with p ho hs hp₀ ht ht' hl hp hu q hq hpq X Y H T E K W C D
  by_cases hm : a (p^2) < mass T (X*Y) 5 ^ 10000000000000
  · exact .inl hm
  obtain ⟨N,_,_,_,_,_,hn,hn',_,_,_,hx,ha,hb,_⟩ := (ho hp hu).resolve_left hm
  have hh : 1<H := lt_of_lt_of_le (show 1<N by omega)
    ((Nat.le_self_pow (by decide) N).trans hn')
  have h₁ := lmono hp.pos (increasing.id_le p)
  obtain ⟨h₂,h₃,h₄⟩ := (hs hp hu q hq hpq).resolve_left hm
  refine .inr ⟨h₂,h₃,fun hne => (h₄ hne).imp_right ?_⟩
  exact fun hs' => old_pair hx (pos _ (by omega)) hh ha hb (ht.trans h₁) (ht'.trans h₁)
    (hl.trans h₁) hm hs'


private theorem high_ratio {A B X Y H E W : ℕ} (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/10000000000000) : ℝ) ≤ L X)
    (ht' : (heightThreshold (1/20000) : ℝ) ≤ L X)
    (hl : 25000000000000*L 2≤L X) (hm : ¬A < mass (A*B) (X*Y) 5 ^ 10000000000000)
    (hw : X<E*W) (hd : E*W ∣ B) (hi : E*W≤Y+4*E)
    (hr : 40*L (radical W) < 40*L (Nat.gcd W Y)+7*L X)
    (he : E^100≤X^27) :
    X < repeatedSixth (A*B) (X*Y) W ^ 1000 := by
  have hx₀ : 0<X := by omega
  have he₀ := Nat.pos_of_mul_pos_right (hx₀.trans hw)
  have hw₀ := Nat.pos_of_mul_pos_left (hx₀.trans hw)
  have h₁ := lpos (by decide : 1<(2:ℕ))
  obtain ⟨_,hhi,_⟩ := early_loss hx hy hh ha hb ht' (by linarith only [hl,h₁]) fun h =>
    hm (h.trans_le (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  have hW := (loss_split hx hy hh ha hb ht hl hm hw₀ ((dvd_mul_left W E).trans hd)).1
  have hg : W.gcd Y ∣ E*W-Y := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _)
    (Nat.gcd_dvd_right ..)
  have h₂ := lmono (Nat.gcd_pos_of_pos_left Y hw₀) (le_trans (Nat.le_of_dvd
    (show 0<E*W-Y by omega) hg) (show E*W-Y≤4*E by omega))
  have h₃ := lmono hx₀ hw.le
  have h₄ := lmono (pow_pos he₀ _) he
  by_contra! h
  have h₅ := lmono (pow_pos (sixth_pos ..) _) h
  rw [lmul (by decide) he₀,show L 4=2*L 2 by simpa using lpow 2 2] at h₂
  rw [lmul he₀ hw₀] at h₃
  rw [lpow,lpow] at h₄
  rw [lpow] at h₅
  norm_num at h₄ h₅
  unfold repeatedSixth at hW
  linarith only [hr,hW,h₂,h₃,h₄,h₅,hhi,hl,lpos hh]

theorem repeated_quotient :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, q.Prime → p+1=2*q →
      let X := a p
      let Y := a (p-1)
      let T := a (p^2)*a (p^2-1)
      let E := a q
      let W := a (p+1)/E
      a (p^2) < mass T (X*Y) 5 ^ 10000000000000 ∨
        (E^100≤X^27 → X < repeatedSixth T (X*Y) W ^ 1000) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [uniform_scale,early_five,eventually_ge_atTop 20,
    h.eventually (eventually_ge_atTop (heightThreshold (1/10000000000000) : ℝ)),
    h.eventually (eventually_ge_atTop (heightThreshold (1/20000) : ℝ)),
    h.eventually (eventually_ge_atTop (25000000000000*L 2))]
    with p ho hs hp₀ ht ht' hl hp hu q hq hpq X Y T E W
  by_cases hm : a (p^2) < mass T (X*Y) 5 ^ 10000000000000
  · exact .inl hm
  let H := (a (p^2)-X)/(X*Y)
  obtain ⟨N,_,_,_,_,_,hn,hn',_,_,_,hx,ha,hb,_⟩ := (ho hp hu).resolve_left hm
  have hh : 1<H := lt_of_lt_of_le (show 1<N by omega)
    ((Nat.le_self_pow (by decide) N).trans hn')
  have h₁ := lmono hp.pos (increasing.id_le p)
  obtain ⟨J,hJ,hJ'⟩ := (hs hp hu).resolve_left fun h' =>
    hm (h'.trans_le (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  have hw : E*W=a (p+1) := Nat.mul_div_cancel' (term_dvd
    (show q ∣ p+1 by rw [hpq];exact dvd_mul_left ..))
  have hd : E*W ∣ a (p^2-1) := hw ▸ term_dvd (show p+1 ∣ p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  have hw' := increasing (show p<p+1 by omega)
  have hw₀ : 0<W := Nat.pos_of_mul_pos_left (show 0<E*W by rw [hw];exact pos _ (by omega))
  have hr := hJ.radical_part hJ' (lt_of_lt_of_le (by omega : 1<p) (increasing.id_le p)) hw₀
    ((dvd_mul_left W E).trans hd)
  have hx' : a p=a (p-1)+1 := hx
  rw [show a p-1=a (p-1) by omega] at hr
  have hi : E*W≤Y+4*E := by
    have h₂ : a (p+1)≤a p+3*a q := by
      apply le_trans _ (Nat.add_le_add_left (half_pair_modulus hq) (a p))
      rw [←hpq,recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have h₃ := pos q hq.pos
    rw [hw]
    change a (p+1)≤a (p-1)+4*a q
    omega
  exact .inr (high_ratio hx (pos _ (by omega)) hh ha hb (ht.trans h₁) (ht'.trans h₁)
    (hl.trans h₁) hm (show X<E*W by rw [hw]; exact hw') hd hi hr)


/-- In the old-prime alternative, every selected prime exhausts its
entire multiplicity in exactly one of E and W. -/
theorem repeated_second_structure {A B X Y E W H : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (hd : E*W ∣ B) :
    let D := repeatedSecond (A*B) Y H
    (D E).Coprime W ∧ (D W).Coprime E ∧
    D E * D W ∣ Y.gcd (H+1) ∧ (D E * D W)^2 ∣ E*W ∧
    (D E * D W).Coprime (B/(E*W)) := by
  intro D
  have ha₀ : 0<A := by rw [ha,hx];positivity
  have hb₀ : 0<B := by rw [hb];positivity
  have h₀ := Nat.mul_pos ha₀ hb₀
  have h₁ : ∀ Z R : ℕ, Z*R=E*W →
      D Z ∣ Y.gcd (H+1) ∧ D Z ^ 2 ∣ Z ∧
      (D Z).Coprime R ∧ (D Z).Coprime (B/(E*W)) := by
    intro Z R hZR
    let J := Y.primeFactors.filter (fun r => r ∣ H+1 ∧ r^2 ∣ Z ∧ (A*B).factorization r=2)
    have hJ (r : ℕ) (hr : r ∈ J) :
        r.Prime ∧ r ∣ Y ∧ r ∣ H+1 ∧ r^2 ∣ Z ∧ ¬ r^3 ∣ B := by
      obtain ⟨h₂,h₃,h₄,h₅⟩ := mem_filter.mp hr
      obtain ⟨hp,hY,_⟩ := Nat.mem_primeFactors.mp h₂
      refine ⟨hp,hY,h₃,h₄,?_⟩
      intro h
      have h₆ := (hp.pow_dvd_iff_le_factorization h₀.ne').mp (dvd_mul_of_dvd_right h A)
      omega
    change (∏ r ∈ J, r) ∣ _ ∧ (∏ r ∈ J, r)^2 ∣ _ ∧
      (∏ r ∈ J, r).Coprime _ ∧ (∏ r ∈ J, r).Coprime _
    refine ⟨?_,?_,?_,?_⟩
    · apply dvd_trans _ (rad_dvd _)
      apply Finset.prod_dvd_prod_of_subset
      intro r hr
      have ⟨hp,h₂,h₃,_⟩ := hJ r hr
      exact Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_gcd h₂ h₃,(Nat.gcd_pos_of_pos_left _ hy).ne'⟩
    · rw [←Finset.prod_pow]
      suffices h : ∀ I : Finset ℕ, I ⊆ J → (∏ r ∈ I, r^2) ∣ Z from h J (Subset.refl _)
      intro I
      induction I using Finset.induction_on with
      | empty => simp
      | @insert a I hI ih =>
        intro hm
        have hp := hJ a (hm (mem_insert_self ..))
        have hi : I ⊆ J := (subset_insert ..).trans hm
        have hc : a.Coprime (∏ r ∈ I, r^2) :=
          Nat.Coprime.prod_right fun r hr =>
            ((Nat.coprime_primes hp.1 (hJ r (hi hr)).1).mpr
              (show a ≠ r from fun he => hI (he.symm ▸ hr))).pow_right 2
        rw [prod_insert hI]
        exact (hc.pow_left 2).mul_dvd_of_dvd_of_dvd hp.2.2.2.1 (ih hi)
    · apply Nat.Coprime.prod_left
      intro r hr
      have ⟨hp,_,_,hZ,hn⟩ := hJ r hr
      apply hp.coprime_iff_not_dvd.mpr
      intro hR
      apply hn
      rw [pow_succ]
      exact (Nat.mul_dvd_mul hZ hR).trans ((dvd_of_eq hZR).trans hd)
    apply Nat.Coprime.prod_left
    intro r hr
    have ⟨hp,_,_,hZ,hn⟩ := hJ r hr
    apply hp.coprime_iff_not_dvd.mpr
    intro hR
    apply hn
    rw [pow_succ]
    have hZ' : r^2 ∣ E*W := by rw [←hZR];exact dvd_mul_of_dvd_left hZ _
    exact (Nat.mul_dvd_mul hZ' hR).trans (dvd_of_eq (Nat.mul_div_cancel' hd))
  obtain ⟨he₁,he₂,he₃,he₄⟩ := h₁ E W rfl
  obtain ⟨hw₁,hw₂,hw₃,hw₄⟩ := h₁ W E (mul_comm ..)
  have hc := he₃.of_dvd_right ((dvd_pow_self (D W) (by decide : 2≠0)).trans hw₂)
  exact ⟨he₃,hw₃,hc.mul_dvd_of_dvd_of_dvd he₁ hw₁,by rw [mul_pow];exact Nat.mul_dvd_mul he₂ hw₂,
    he₄.mul_left hw₄⟩

/-- The two parts of the old-prime alternative have different sources
in Y. Only primes of the difference of the doubling ratios can migrate
from K to the repeated part of W. -/
theorem repeated_second_source {A B X Y E W H K F : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (hd : E*W ∣ B) (he : E=F+1) (hk : Y=K*F) :
    let D := repeatedSecond (A*B) Y H
    let d := W-K+(K-W)
    D E ∣ K ∧ D W ∣ d*F ∧ Nat.gcd (D W) K ∣ d ∧ D E*D W ∣ E*W-Y := by
  intro D d
  obtain ⟨_,_,hy₀,he₀,_⟩ := repeated_second_structure hx hy ha hb hd
  have hy₁ : D E * D W ∣ Y := hy₀.trans (Nat.gcd_dvd_left ..)
  have he₁ : D E * D W ∣ E*W :=
    (dvd_pow_self _ (by decide : 2≠0)).trans he₀
  have he₂ : D E ∣ E := by
    apply dvd_trans _ (rad_dvd E)
    unfold D repeatedSecond
    apply Finset.prod_dvd_prod_of_subset
    intro r hr
    have ⟨h₁,_,h₂,_⟩ := mem_filter.mp hr
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h₁,
      (dvd_pow_self _ (by decide : 2≠0)).trans h₂,by omega⟩
  have hw₀ := Nat.pos_of_dvd_of_pos hd (show 0<B by rw [hb];positivity)
  have hw₁ : D W ∣ W := by
    apply dvd_trans _ (rad_dvd W)
    unfold D repeatedSecond
    apply Finset.prod_dvd_prod_of_subset
    intro r hr
    have ⟨h₁,_,h₂,_⟩ := mem_filter.mp hr
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h₁,
      (dvd_pow_self _ (by decide : 2≠0)).trans h₂,(Nat.pos_of_mul_pos_left hw₀).ne'⟩
  have hco : E.Coprime F := by
    rw [he,Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  refine ⟨(hco.of_dvd_left he₂).dvd_of_dvd_mul_right ?_,?_,?_,Nat.dvd_sub he₁ hy₁⟩
  · rw [←hk]
    exact (dvd_mul_right ..).trans hy₁
  · have h₁ : D W ∣ W*F := dvd_mul_of_dvd_left hw₁ _
    have h₂ : D W ∣ K*F := (dvd_mul_left ..).trans (hy₁.trans (dvd_of_eq hk))
    rw [show d*F=(W*F-K*F)+(K*F-W*F) by unfold d;rw [add_mul,Nat.sub_mul,Nat.sub_mul]]
    exact dvd_add (Nat.dvd_sub h₁ h₂) (Nat.dvd_sub h₂ h₁)
  have h₁ := (Nat.gcd_dvd_left (D W) K).trans hw₁
  have h₂ := Nat.gcd_dvd_right (D W) K
  exact dvd_add (Nat.dvd_sub h₁ h₂) (Nat.dvd_sub h₂ h₁)

#print axioms repeated_exact
#print axioms repeated_quotient
#print axioms repeated_second_structure
#print axioms repeated_second_source
end A211384ABC
