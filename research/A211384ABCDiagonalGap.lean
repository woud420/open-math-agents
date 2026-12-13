import A211384ABCDiagonalPair
import A211384ABCPellGapModulus

/-!
# Repetition at composite half-indices

Write E=F+G for the two terms at q and q−1. A small increment G and
a small relative jump at 2q force a repeated part in E or in a(2q)/E.
The off-diagonal case uses only the squarefree divisor bound.
-/

namespace A211384Bridge
open A211384ABC OAI.NumberTheory.ABC Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 10000000000000

namespace RadGap
variable {X Y P K W E F G N : ℕ}

private theorem common (he : E=F+G) (hk : Y=K*F) :
    Nat.gcd E Y ∣ G*K := by
  rw [mul_comm G]
  apply (Nat.dvd_add_right (Nat.gcd_dvd_right E Y)).mp
  rw [hk,←mul_add,←he]
  exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _

private theorem offsets (he : E=F+G) (hk : Y=K*F)
    (hw : P=E*W) (hx : X=Y+1) (hp : X<P) (hi : P≤Y+N*E) (hne : K≠W)
    (hG : 0<G) (hG₀ : G≤N) :
    Nat.gcd (Nat.gcd E W) Y * E ≤ N^2*max K E := by
  let g := Nat.gcd (Nat.gcd E W) Y
  have hg : g ∣ G*K :=
    (Nat.dvd_gcd ((Nat.gcd_dvd_left (Nat.gcd E W) Y).trans (Nat.gcd_dvd_left ..))
      (Nat.gcd_dvd_right ..)).trans (common he hk)
  have hg' : g ∣ G*W := dvd_mul_of_dvd_right
    ((Nat.gcd_dvd_left (Nat.gcd E W) Y).trans (Nat.gcd_dvd_right ..)) _
  have h₀ : E*K=Y+K*G := by rw [mul_comm,he,mul_add,hk]
  rw [sq,mul_assoc]
  rcases lt_or_gt_of_ne hne with h|h
  · have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left h hG))
      (Nat.dvd_sub hg' hg)
    have h₂ := Nat.mul_le_mul_left E h₁
    rw [←Nat.mul_sub,mul_left_comm E,Nat.mul_sub,h₀,←hw,mul_comm E g] at h₂
    exact h₂.trans (Nat.mul_le_mul hG₀ ((show P-(Y+K*G)≤N*E by omega).trans
      (Nat.mul_le_mul_left _ (le_max_right ..))))
  · have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left h hG))
      (Nat.dvd_sub hg hg')
    have h₂ := Nat.mul_le_mul_left E h₁
    rw [←Nat.mul_sub,mul_left_comm E,Nat.mul_sub,h₀,←hw,mul_comm E g] at h₂
    exact h₂.trans (Nat.mul_le_mul hG₀ ((show Y+K*G-P≤K*G by omega).trans
      (by rw [mul_comm K]; exact Nat.mul_le_mul hG₀ (le_max_left ..))))

theorem bound (he : E=F+G) (hk : Y=K*F)
    (hw : P=E*W) (hx : X=Y+1) (hp : X<P) (hi : P≤Y+N*E) (hf : 0<F) (hk' : 0<K)
    (hn : 100≤N) (hG : 0<G) (hG₀ : G≤N) (hl : 1000000*L N ≤ L X)
    (hsl : 1000000000*L 2≤L X) (hs : ∀ z : ℕ, z ∣ P → 40*L (radical z) < 40*L (Nat.gcd z Y)+7*L X)
    (hd : K=W → (radical E)^100000000 < E^99999999) :
    (radical E*radical W)^500000000 < X^499999999 := by
  have h₂ := lpos (by omega : 1<N)
  have hN : 0<N := by omega
  have hG₁ := lmono hG hG₀
  have he' : 0<E := by omega
  have hx' : 0<X := by omega
  have hp' : 0<P := by omega
  have hw' : 0<W := Nat.pos_of_mul_pos_left (show 0<E*W by omega)
  have h₀ : K*E=Y+K*G := by rw [he,mul_add,hk]
  have h₁ : K≤Y := by rw [hk]; exact Nat.le_mul_of_pos_right _ hf
  have hn' : N+1≤N^2 := by nlinarith
  have hw₁ : W≤N^2*K := by
    have h₃ : W≤K+N := by
      apply Nat.le_of_mul_le_mul_left _ he'
      rw [←hw,mul_comm E,add_mul]
      omega
    apply h₃.trans
    have := Nat.mul_le_mul_right K hn'
    rw [add_mul,one_mul] at this
    have := Nat.le_mul_of_pos_right N hk'
    omega
  have hp₁ := Nat.le_of_dvd (show 0<P-Y by omega)
    (Nat.dvd_sub (Nat.gcd_dvd_left P Y) (Nat.gcd_dvd_right P Y))
  have he₂ : K*E≤N^2*X := by
    have := Nat.mul_le_mul hG₀ (show K≤X by omega)
    rw [mul_comm G] at this
    have := Nat.mul_le_mul_right X hn'
    rw [add_mul,one_mul] at this
    omega
  by_contra! h
  have h₃ := lmono (pow_pos hx' _) h
  rw [lpow,lpow,lmul (rad_pos he') (rad_pos hw')] at h₃
  norm_num at h₃
  rcases eq_or_ne K W with hkw|hne
  · have h₄ := lmono (pow_pos (rad_pos he') _) (hd hkw).le
    rw [lpow,lpow] at h₄
    norm_num at h₄
    have h₅ := lmono hx' (show X≤E*W by omega)
    rw [lmul he' hw'] at h₅
    have h₆ : W*G≤N*E := by rw [hkw,mul_comm W E] at h₀;omega
    have h₇ := lmono hw' ((Nat.le_mul_of_pos_right _ hG).trans h₆)
    rw [lmul hN he'] at h₇
    have hf₀ : G≤F := by
      by_contra! hnF
      have h₈ := lmono he' (show E≤N^2 by nlinarith only [hn,hnF,hG₀,he])
      rw [lpow] at h₈
      norm_num at h₈
      linarith only [h₅,h₇,h₈,hl,h₂]
    have h₈ : P≤2*X := by
      rw [hw,he,add_mul,mul_comm F W,mul_comm G W]
      rw [hkw] at hk
      nlinarith only [Nat.mul_le_mul_left W hf₀,hk,hx]
    have h₉ := lmono hp' h₈
    rw [hw,lmul he' hw',lmul (by decide) hx'] at h₉
    linarith only [h₃,h₄,h₅,h₇,h₉,hsl,hl,h₂,rad_le hw']
  have he₄ := lmono (Nat.mul_pos hk' he') he₂
  have hw₂ := lmono hw' hw₁
  have hp₂ := lmono (Nat.gcd_pos_of_pos_left _ hp') (show Nat.gcd P Y≤N*E by omega)
  have hg₃ := lmono (Nat.gcd_pos_of_pos_left _ he') (Nat.le_of_dvd (Nat.mul_pos hG hk') (common he hk))
  rw [lmul hk' he',lmul (pow_pos hN _) hx',lpow] at he₄
  rw [lmul (pow_pos hN _) hk',lpow] at hw₂
  rw [lmul hN he'] at hp₂
  rw [lmul hG hk'] at hg₃
  norm_num at he₄ hw₂
  have he₅ := hs E (by rw [hw]; exact dvd_mul_right ..)
  have hp₃ := hs P dvd_rfl
  have hg₄ := offsets he hk hw hx hp hi hne hG hG₀
  have hg' := Nat.gcd_pos_of_pos_left W he'
  have hg₅ := lmono (Nat.mul_pos (Nat.gcd_pos_of_pos_left Y hg') he') hg₄
  rw [lmul (Nat.gcd_pos_of_pos_left Y hg') he',lmul (pow_pos hN _) (by omega),lpow] at hg₅
  norm_num at hg₅
  have hg₆ := hs (Nat.gcd E W) ((Nat.gcd_dvd_left ..).trans
    (show E ∣ P by rw [hw]; exact dvd_mul_right ..))
  have hr₁ : radical (Nat.gcd E W) * radical P = radical E * radical W := by
    rw [hw]
    exact Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul E W id
  have hr₂ := congrArg L hr₁
  rw [lmul (rad_pos hg') (rad_pos hp'),lmul (rad_pos he') (rad_pos hw')] at hr₂
  rcases le_total K E with h|h
  · rw [max_eq_right h] at hg₅
    linarith only [he₅,hg₃,hp₃,hp₂,hg₅,hg₆,hr₂,hw₂,rad_le hw',he₄,hl,h₂,hG₁,h₃]
  · rw [max_eq_left h] at hg₅
    have hg₇ := lmono hg' (Nat.gcd_le_left W he')
    linarith only [hp₃,hp₂,hg₅,hg₆,hr₂,rad_le hg',hg₇,he₄,hl,h₂,h₃]

end RadGap

/-- For composite or prime q, small increments at the half-index
and in passing from p−1 to p+1 force repetitions within the factors. -/
theorem repeated_gap :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, p+1=2*q →
      let E := a q
      let W := a (p+1)/E
      let G := E-a (q-1)
      let H := (a (p^2)-a p)/(a p*a (p-1))
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 10000000000000 ∨
        (∀ J : ℕ, G^100000000≤H → J^100000000≤H → a (p+1)≤a (p-1)+J*E →
          (radical E * radical W)^500000000 < (a p)^499999999) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [uniform_scale,early_five,
    h.eventually (eventually_ge_atTop (1000000000*L 2)),eventually_ge_atTop 20]
    with p hu₀ he₀ hl hp₀ hp hu q hpq E W G H
  by_cases hm : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 10000000000000
  · exact .inl hm
  right
  intro J hg hj hi
  obtain ⟨N,D,Q,f,I,c,hn,hn',hmax,_,_,hx,_,hb,hxl,hxu,hd,hd',hq,hq',_,ht,_,hi'⟩ :=
    (hu₀ hp hu).resolve_left hm
  change N^100000000≤H at hn'
  change H^3≤N*a p at hxl
  change D*(a (p-1)*H+1)=(H-1)*I*c^6 at hi'
  change a (p^2-1)=a (p-1)*(a p*H+1) at hb
  have hG := hmax _ hg
  have hJ := hmax _ hj
  have hh : 1<H := lt_of_lt_of_le (show 1<N by omega)
    ((Nat.le_self_pow (by decide) N).trans hn')
  have hx' := pos p hp.pos
  have hN : 0<N := by omega
  have h₀ := lmono (pow_pos hN _) hn'
  have h₁ := lmono (pow_pos (show 0<H by omega) _) hxl
  rw [lpow] at h₀
  rw [lpow,lmul hN hx'] at h₁
  norm_num at h₀ h₁
  have h₂ : 1000000*L N≤L (a p) := by linarith only [h₀,h₁,lpos hh]
  have h₃ := le_trans (show 1000000000*L 2≤L p from hl) (lmono hp.pos (increasing.id_le p))
  have he : E=a (q-1)+G := by
    unfold G E
    have := increasing (show q-1<q by omega)
    omega
  have hG₀ : 0<G := by
    have : a (q-1)<E := increasing (by omega)
    omega
  let K := a (p-1)/a (q-1)
  have hk : a (p-1)=K*a (q-1) := by
    rw [mul_comm K,Nat.mul_div_cancel' (term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩))]
  have hkp : 0<K := Nat.pos_of_mul_pos_right (show 0<K*a (q-1) from hk ▸ pos _ (by omega))
  have hw : a (p+1)=E*W := (Nat.mul_div_cancel' (term_dvd
    (show q ∣ p+1 by rw [hpq];exact dvd_mul_left ..))).symm
  have hp' := increasing (show p<p+1 by omega)
  have hi₀ := hi.trans (Nat.add_le_add_left (Nat.mul_le_mul_right E hJ) _)
  have h₄ := term_dvd (show p+1 ∣ p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  apply RadGap.bound he hk hw hx hp' hi₀ (pos _ (by omega)) hkp hn hG₀ hG h₂ h₃
  · intro z hz
    obtain ⟨H',hh',hb'⟩ := (he₀ hp hu).resolve_left fun h' =>
      hm (h'.trans_le (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
    have hz' := Nat.pos_of_dvd_of_pos hz (pos (p+1) (by omega))
    have h₅ := hh'.radical_part hb' (lt_of_lt_of_le (by omega : 1<p) (increasing.id_le p))
      hz' (hz.trans h₄)
    rwa [show a p-1=a (p-1) by omega] at h₅
  intro hwk
  have hw' : a (p+1)=K*E := by rw [hw,hwk,mul_comm]
  have hx₁ : a p=K*a (q-1)+1 := by rw [hx,hk]
  have hke : K*G≤N*E := by
    have h₅ : a (p+1)=a (p-1)+K*G := by rw [hw',he,mul_add,hk]
    omega
  have hev : E ∣ G*(a p*H+1) := by
    rw [hw',hb,hk,mul_assoc] at h₄
    apply (Nat.dvd_add_right (Nat.dvd_of_mul_dvd_mul_left hkp h₄)).mp
    rw [←add_mul,←he]
    exact dvd_mul_right ..
  have hdiv : H-1 ∣ D*a p := by
    have h₅ : H-1 ∣ D*(a (p-1)*H+1) := by rw [hi',mul_assoc];exact dvd_mul_right ..
    have h₆ : D*(a (p-1)*H+1)=(H-1)*(D*a (p-1))+D*a p := by
      rw [hx]
      have h₇ : H-1+1=H := by omega
      linear_combination D*a (p-1)*h₇.symm
    rw [h₆] at h₅
    exact (Nat.dvd_add_right (dvd_mul_right ..)).mp h₅
  by_contra! hla
  exact Diagonal.obstruct_general hn hn' hxl hxu hd hd' hq hq' ht he hG₀ hG hx₁ hkp hke hev hdiv hla

#print axioms repeated_gap


/-- Removing the shared part gives a smaller bound than using
the full lcm of the prime cofactor terms. -/
theorem relative_increment {p q U : ℕ} (hp : p.Prime) (hq : 3≤q) (hpq : p+1=2*q)
    (hu : 0<U) (hud : ∀ r ∈ q.primeFactors, a (gapDivisor q r) ∣ U) :
    a q-a (q-1) ≤ Nat.gcd (a q) U ∧
    a (p+1)≤a (p-1)+(U/Nat.gcd (a q) U+1)*a q := by
  have hq' : 0<q := by omega
  have h₀ := pos q hq'
  obtain ⟨hg,hw⟩ := gap_divisors hq' hud
  have h₁ : a q-a (q-1)≤q.properDivisors.lcm a := by
    apply Nat.sub_le_iff_le_add.mpr
    rw [recurrence q hq,add_mul,one_mul,add_comm _ (a (q-1))]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have h₂ : a (p+1)≤a p+(2*q).properDivisors.lcm a := by
    rw [←hpq,recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have h₃ : (a q).lcm U=U/Nat.gcd (a q) U*a q := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left U h₀)
    rw [Nat.gcd_mul_lcm,←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),mul_comm]
  have h₄ := h₂.trans (Nat.add_le_add_left (Nat.le_of_dvd (Nat.lcm_pos h₀ hu) hw) _)
  rw [h₃] at h₄
  refine ⟨h₁.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left U h₀) hg),?_⟩
  rw [add_mul,one_mul]
  have hx := OMA.A211384.prime_increment p (by omega) hp
  omega

/-- A sufficient criterion involving only the prime divisors of q. -/
theorem repeated_modulus :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, p+1=2*q →
      let E := a q
      let W := a (p+1)/E
      let H := (a (p^2)-a p)/(a p*a (p-1))
      let U := gapModulus q
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 10000000000000 ∨
        ((U+1)^100000000≤H ∨
          ((E-a (q-1))^100000000≤H ∧ (U/Nat.gcd E U+1)^100000000≤H) →
            (radical E * radical W)^500000000 < (a p)^499999999) := by
  filter_upwards [repeated_gap,eventually_ge_atTop 20] with p h hp₀ hp hu q hpq E W H U
  rcases h hp hu q hpq with hm|h₀
  · exact .inl hm
  have hq : 3≤q := by omega
  have hU : 0<U := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro r hr
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpr.pos
    exact (pos _ (show 0<gapDivisor q r by unfold gapDivisor; split <;> omega)).ne'
  obtain ⟨h₁,h₂⟩ := relative_increment hp hq hpq hU
    (fun _ hr => Finset.dvd_lcm (f:=fun r => a (gapDivisor q r)) hr)
  have h₃ := Nat.gcd_le_right E hU
  right
  rintro (h|⟨hg,hj⟩)
  · exact h₀ _ ((Nat.pow_le_pow_left (h₁.trans (h₃.trans (Nat.le_succ _))) _).trans h)
      ((Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.div_le_self _ _) 1) _).trans h) h₂
  exact h₀ _ hg hj h₂

#print axioms repeated_modulus

end A211384Bridge
