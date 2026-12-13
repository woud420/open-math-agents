import A211384ABCRepeatedSix

/-!
# Repetition in the two factors of a(p+1)

For any z dividing Y·V, first remove y = gcd(z,Y). Repeated primes
in z/y come from the upper twist. Those shared by y and z/y divide H+1.
The contribution from repetitions already in y is bounded by the loss
of Y. This separates the two possible sources of a large repeated part.
-/

namespace A211384ABC
open A211384Bridge Filter Finset OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000000000000

def sharedRepeat (Y H z : ℕ) := radical ((Nat.gcd Y (H+1)).gcd (excess z))

theorem sharedRepeat_pos {Y H z : ℕ} (hy : 0<Y) : 0<sharedRepeat Y H z :=
  rad_pos (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hy))

theorem sharedRepeat_eq {Y H z : ℕ} (hy : 0<Y) :
    sharedRepeat Y H z = ∏ r ∈ Y.primeFactors.filter
      (fun r => r ∣ H+1 ∧ r^2 ∣ z), r := by
  unfold sharedRepeat radical
  congr 1
  ext r
  have hn := (Nat.gcd_pos_of_pos_left (excess z) (Nat.gcd_pos_of_pos_left (H+1) hy)).ne'
  simp only [mem_filter, Nat.mem_primeFactors, Nat.dvd_gcd_iff]
  by_cases hp : r.Prime
  · rw [excess_iff hp]
    exact ⟨fun ⟨hp, ⟨⟨h₁,h₂⟩,h₃⟩,_⟩ => ⟨⟨hp,h₁,hy.ne'⟩,h₂,h₃⟩,
      fun ⟨⟨hp,h₁,_⟩,h₂,h₃⟩ => ⟨hp,⟨⟨h₁,h₂⟩,h₃⟩,hn⟩⟩
  simp [hp]

private theorem repeated_mono {T S u z : ℕ} (h : u ∣ z) :
    repeatedSixth T S u ∣ repeatedSixth T S z := by
  rw [repeatedSixth_eq,repeatedSixth_eq]
  apply Finset.prod_dvd_prod_of_subset
  intro r hr
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨h₁,h₂.trans h,h₃⟩

private theorem shared_dvd {X Y H y u z : ℕ} (hx : X=Y+1) (hy : 0<Y) (hz : z=y*u)
    (hy₁ : y ∣ Y) (hu : u ∣ X*H+1) :
    radical (y.gcd u) ∣ sharedRepeat Y H z := by
  rw [sharedRepeat_eq hy]
  apply Finset.prod_dvd_prod_of_subset
  intro r hr
  have ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have h₁ := hd.trans (Nat.gcd_dvd_left ..)
  have h₂ := hd.trans (Nat.gcd_dvd_right ..)
  have h₃ := h₁.trans hy₁
  have h₄ := Nat.dvd_sub (h₂.trans hu) (dvd_mul_of_dvd_left h₃ H)
  rw [show X*H+1-Y*H=H+1 by rw [hx,add_mul,one_mul];omega] at h₄
  refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h₃,hy.ne'⟩, h₄, ?_⟩
  rw [sq,hz]
  exact Nat.mul_dvd_mul h₁ h₂

theorem loss_split {A B X Y H z : ℕ} (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/10000000000000) : ℝ) ≤ L X)
    (hl : 25000000000000*L 2≤L X) (hm : ¬A < mass (A*B) (X*Y) 5 ^ 10000000000000)
    (hz : 0<z) (hd : z ∣ B) :
    let C := repeatedSixth (A*B) (X*Y) z
    L z - L (radical z) ≤ L (z.gcd Y) + 6*L C + L H/100000000 ∧
    L z - L (radical z) ≤ L Y - L (radical Y) + L (sharedRepeat Y H z) + 6*L C +
      L H/100000000 := by
  intro C
  let y := z.gcd Y
  let u := z/y
  have hy₀ : 0<y := Nat.gcd_pos_of_pos_left _ hz
  have hy₁ : y ∣ Y := Nat.gcd_dvd_right ..
  have hy₂ : y ∣ z := Nat.gcd_dvd_left ..
  have hu₀ : 0<u := Nat.div_pos (Nat.le_of_dvd hz hy₂) hy₀
  have hu₁ : u ∣ X*H+1 := by
    apply (Nat.coprime_div_gcd_div_gcd hy₀).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hy₀
    rw [←mul_assoc,Nat.mul_div_cancel' hy₂,Nat.mul_div_cancel' hy₁]
    exact hd.trans (dvd_of_eq hb)
  have hu₂ : u ∣ z := Nat.div_dvd_of_dvd hy₂
  have hzu : z=y*u := (Nat.mul_div_cancel' hy₂).symm
  obtain ⟨R,hr,hr',hrd⟩ := upper_excess hx hy hh ha hb ht hl hm hu₀ hu₁
  have hc : 0<C := sixth_pos ..
  have h₀ := lmono (excess_pos hu₀) (Nat.le_of_dvd (Nat.mul_pos (pow_pos hc 6) (pow_pos hr 8))
    (hrd.trans (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (repeated_mono hu₂) _) dvd_rfl)))
  have h₁ := lmono (pow_pos hr _) hr'.le
  have h₂ := lmul (excess_pos hu₀) (rad_pos hu₀)
  have h₃ := lmul hy₀ hu₀
  have h₄ := lmono (rad_pos hu₀) (Nat.le_of_dvd (rad_pos hz)
    (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono hu₂ hz.ne')))
  rw [lmul (pow_pos hc 6) (pow_pos hr 8),lpow,lpow] at h₀
  rw [lpow] at h₁
  rw [excess_mul] at h₂
  rw [←hzu] at h₃
  norm_num at h₀ h₁
  refine ⟨?_, ?_⟩
  · change _ ≤ L y + _ + _
    linarith only [h₀,h₁,h₂,h₃,h₄,lpos hh]
  have hg := rad_pos (Nat.gcd_pos_of_pos_left u hy₀)
  have h₅ := lmono hg (Nat.le_of_dvd (sharedRepeat_pos hy) (shared_dvd hx hy hzu hy₁ hu₁))
  have he : radical (y.gcd u) * radical z = radical y * radical u := by
    rw [hzu]
    exact Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul y u id
  have h₆ := congrArg L he
  rw [lmul hg (rad_pos hz),lmul (rad_pos hy₀) (rad_pos hu₀)] at h₆
  linarith only [h₀,h₁,h₂,h₃,h₅,h₆,lpos hh,loss_mono hy hy₁]


private theorem split_arithmetic {A B X Y H E F W K : ℕ} (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/10000000000000) : ℝ) ≤ L X)
    (ht' : (heightThreshold (1/20000) : ℝ) ≤ L X)
    (hl : 25000000000000*L 2≤L X) (hm : ¬A < mass (A*B) (X*Y) 5 ^ 10000000000000)
    (he : E=F+1) (hk : Y=K*F) (hw : X<E*W) (hd : E*W ∣ B)
    (hr : (radical E)^40 < K^40*X^7)
    (hr' : K≠W → (radical E*radical W)^25 < X^24) :
    let C := repeatedSixth (A*B) (X*Y)
    (K^100≤X^27 → X < (C E)^1000) ∧
    (K≠W → X < (C E * C W)^400 ∨
      X < (sharedRepeat Y H E * sharedRepeat Y H W)^50) := by
  intro C
  have hx₀ : 0<X := by omega
  have hk₀ := Nat.pos_of_mul_pos_right (show 0<K*F by omega)
  have he₀ : 0<E := by omega
  have hw₀ := Nat.pos_of_mul_pos_left (show 0<E*W by omega)
  have hc : 0<C E := sixth_pos ..
  have hc' : 0<C W := sixth_pos ..
  have h₁ := lpos (by decide : 1<(2:ℕ))
  obtain ⟨hyl,hhi,_⟩ := early_loss hx hy hh ha hb ht' (by linarith only [hl,h₁]) fun h =>
    hm (h.trans_le (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  have hE := loss_split hx hy hh ha hb ht hl hm he₀ ((dvd_mul_right E W).trans hd)
  constructor
  · intro hK
    have hco : Nat.Coprime E F := by
      rw [he,Nat.coprime_self_add_left]
      exact Nat.coprime_one_left _
    have hg : Nat.gcd E Y ∣ K := by
      apply (hco.coprime_dvd_left (Nat.gcd_dvd_left E Y)).dvd_of_dvd_mul_right
      rw [←hk]
      exact Nat.gcd_dvd_right ..
    have h₂ := lmono (Nat.gcd_pos_of_pos_left Y he₀) (Nat.le_of_dvd hk₀ hg)
    have h₃ := lmono hx₀ (show X≤K*E by rw [he,mul_add,mul_one]; omega)
    have h₄ := lmono (pow_pos (rad_pos he₀) _) hr.le
    have h₅ := lmono (pow_pos hk₀ _) hK
    by_contra! h
    have h₆ := lmono (pow_pos hc _) h
    rw [lmul hk₀ he₀] at h₃
    rw [lpow,lmul (by positivity) (by positivity),lpow,lpow] at h₄
    rw [lpow,lpow] at h₅
    rw [lpow] at h₆
    norm_num at h₄ h₅ h₆
    linarith only [hE.1,h₂,h₃,h₄,h₅,h₆,hhi,lpos hh]
  intro hne
  have hW := loss_split hx hy hh ha hb ht hl hm hw₀ ((dvd_mul_left W E).trans hd)
  have h₂ := lmono hx₀ hw.le
  have h₃ := lmono (pow_pos (Nat.mul_pos (rad_pos he₀) (rad_pos hw₀)) _) (hr' hne).le
  have h₄ := loss_mono (Nat.mul_pos hx₀ hy) (dvd_mul_left Y X)
  by_contra! h
  have h₅ := lmono (pow_pos (Nat.mul_pos hc hc') _) h.1
  have h₆ := lmono (pow_pos (Nat.mul_pos (sharedRepeat_pos hy) (sharedRepeat_pos hy)) _) h.2
  rw [lmul he₀ hw₀] at h₂
  rw [lpow,lmul (rad_pos he₀) (rad_pos hw₀),lpow] at h₃
  rw [lpow,lmul hc hc'] at h₅
  rw [lpow,lmul (sharedRepeat_pos hy) (sharedRepeat_pos hy)] at h₆
  norm_num at h₃ h₅ h₆
  linarith only [hE.2,hW.2,h₂,h₃,h₄,h₅,h₆,hhi,hyl,rad_le (show 0<H by omega),lpos hh]

theorem repeated_split :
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
      a (p^2) < mass T (X*Y) 5 ^ 10000000000000 ∨
        (K^100≤X^27 → X < (C E)^1000) ∧
        (K=W → H < (C E)^1000000000) ∧
        (K≠W → X < (C E * C W)^400 ∨
          X < (sharedRepeat Y H E * sharedRepeat Y H W)^50) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [uniform_scale,diagonal_six,radical_pair,eventually_ge_atTop 20,
    h.eventually (eventually_ge_atTop (heightThreshold (1/10000000000000) : ℝ)),
    h.eventually (eventually_ge_atTop (heightThreshold (1/20000) : ℝ)),
    h.eventually (eventually_ge_atTop (25000000000000*L 2))]
    with p ho hs hr hp₀ ht ht' hl hp hu q hq hpq X Y H T E K W C
  by_cases hm : a (p^2) < mass T (X*Y) 5 ^ 10000000000000
  · exact .inl hm
  obtain ⟨N,_,_,_,_,_,hn,hn',_,_,_,hx,ha,hb,_⟩ := (ho hp hu).resolve_left hm
  have hh : 1<H := lt_of_lt_of_le (show 1<N by omega)
    ((Nat.le_self_pow (by decide) N).trans hn')
  have h₁ := lmono hp.pos (increasing.id_le p)
  have h₂ := (hr q hpq hq hp hu).resolve_left fun h' =>
    hm (h'.trans_le (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  have hk : Y=K*a (q-1) := by
    rw [mul_comm K,Nat.mul_div_cancel' (term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩))]
  have hw : E*W=a (p+1) := Nat.mul_div_cancel' (term_dvd
    (show q ∣ p+1 by rw [hpq];exact dvd_mul_left ..))
  have hd : E*W ∣ a (p^2-1) := hw ▸ term_dvd (show p+1 ∣ p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  have h₃ := split_arithmetic hx (pos _ (by omega)) hh ha hb (ht.trans h₁) (ht'.trans h₁)
    (hl.trans h₁) hm (OMA.A211384.prime_increment q (by omega) hq) hk
    (show X<E*W by rw [hw];exact increasing (by omega)) hd h₂.1 h₂.2.2.2
  exact .inr ⟨h₃.1,fun h' => (hs hp hu q hq hpq h').resolve_left hm,h₃.2⟩

#print axioms repeated_split
end A211384ABC
