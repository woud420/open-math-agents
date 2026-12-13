import A211384BridgeHalf
import A211384ABCPellTinyPair

/-!
# Repetition in the upper-half product

Write p+1=2q with p and q prime, E=a(q), K=a(p−1)/a(q−1), W=a(p+1)/E.
Small mass at multiplicity five forces a large repeated part of a(p+1).
Except on the diagonal K=W, repetitions already occur inside E or W.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
open OAI.NumberTheory.ABC
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 30000000

theorem Early.radical_part {p H z : ℕ} (h : Early p H)
    (hb : a (p^2-1)=(a p-1)*(a p*H+1)) (hx : 1<a p)
    (hz : 0<z) (hd : z ∣ a (p^2-1)) :
    40*L (radical z) < 40*L (Nat.gcd z (a p-1))+7*L (a p) := by
  have hs : Squarefree (radical z) := by
    change Squarefree (∏ t ∈ z.primeFactors, t)
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
      fun _ hp => (Nat.prime_of_mem_primeFactors hp).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  let g := Nat.gcd (radical z) (a p-1)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (rad_pos hz)
  have hg' : g ∣ radical z := Nat.gcd_dvd_left ..
  have hg₁ : g ∣ Nat.gcd z (a p-1) :=
    Nat.dvd_gcd (hg'.trans (rad_dvd z)) (Nat.gcd_dvd_right ..)
  have hg₂ := lmono hg (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hz) hg₁)
  have ht := Nat.div_dvd_of_dvd hg'
  have ht₁ := h.small_part hb (hs.squarefree_of_dvd ht) (ht.trans ((rad_dvd z).trans hd))
    (Nat.coprime_div_gcd_of_squarefree hs (by omega : a p-1≠0))
  have ht₂ : 0<radical z/g := Nat.pos_of_dvd_of_pos ht (rad_pos hz)
  have ht₃ : L ((radical z/g)^40) < L ((a p)^7) := Real.log_lt_log
    (by exact_mod_cast pow_pos ht₂ 40) (by exact_mod_cast ht₁)
  rw [lpow,lpow] at ht₃
  norm_num at ht₃
  have hl := lmul ht₂ hg
  rw [Nat.div_mul_cancel hg'] at hl
  linarith only [hl,ht₃,hg₂]

namespace RadPair

private theorem endpoint {X Y P K W E F : ℕ} (he : E=F+1) (hk : Y=K*F)
    (hw : P=E*W) (hx : X=Y+1) (hp : X<P) (hi : P≤Y+4*E) (hf : 0<F) (hk' : 0<K) :
    X≤K*E ∧ K*E≤2*X ∧ W≤8*K ∧ Nat.gcd P Y≤4*E ∧
    Nat.gcd E Y ∣ K ∧ Nat.gcd (Nat.gcd E W) Y ∣ K := by
  have h₀ : K*E=Y+K := by rw [he,mul_add,mul_one,hk]
  have h₁ : K≤Y := by rw [hk]; exact Nat.le_mul_of_pos_right _ hf
  have h₂ : W≤8*K := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<E by omega)
    have h₃ : E ≤ K*E := Nat.le_mul_of_pos_left _ hk'
    rw [←hw,mul_comm E,mul_assoc 8]
    omega
  have h₃ := Nat.le_of_dvd (show 0<P-Y by omega)
    (Nat.dvd_sub (Nat.gcd_dvd_left P Y) (Nat.gcd_dvd_right P Y))
  have h₄ : Nat.Coprime E F := by
    rw [he,Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  have h₅ : Nat.gcd E Y ∣ K := by
    apply (h₄.coprime_dvd_left (Nat.gcd_dvd_left E Y)).dvd_of_dvd_mul_right
    rw [←hk]
    exact Nat.gcd_dvd_right ..
  exact ⟨by omega,by omega,h₂,by omega,h₅,
    (Nat.dvd_gcd ((Nat.gcd_dvd_left (Nat.gcd E W) Y).trans (Nat.gcd_dvd_left ..))
      (Nat.gcd_dvd_right ..)).trans h₅⟩

private theorem off_diagonal {X Y P K W E F : ℕ} (he : E=F+1) (hk : Y=K*F)
    (hw : P=E*W) (hx : X=Y+1) (hp : X<P) (hi : P≤Y+4*E) (hne : K≠W)
    (hg : Nat.gcd (Nat.gcd E W) Y ∣ K) :
    Nat.gcd (Nat.gcd E W) Y * E ≤ 4*max K E := by
  let g := Nat.gcd (Nat.gcd E W) Y
  have hg' : g ∣ W := (Nat.gcd_dvd_left (Nat.gcd E W) Y).trans (Nat.gcd_dvd_right ..)
  have h₀ : E*K=Y+K := by rw [mul_comm,he,mul_add,mul_one,hk]
  rcases lt_or_gt_of_ne hne with h|h
  · have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hg' hg)
    have h₂ := Nat.mul_le_mul_left E h₁
    rw [Nat.mul_sub,h₀,←hw,mul_comm E g] at h₂
    exact le_trans (by omega : g*E≤4*E) (Nat.mul_le_mul_left _ (le_max_right ..))
  · have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hg hg')
    have h₂ := Nat.mul_le_mul_left E h₁
    rw [Nat.mul_sub,h₀,←hw,mul_comm E g] at h₂
    exact le_trans (by omega : g*E≤4*K) (Nat.mul_le_mul_left _ (le_max_left ..))

private theorem transfer {x y a b : ℕ} (hy : 0<y) (h : a*L x < b*L y) :
    x^a < y^b := by
  by_contra! he
  have h' := lmono (pow_pos hy b) he
  rw [lpow,lpow] at h'
  exact h.not_ge h'

private theorem bounds {X Y P K W E F : ℕ} (he : E=F+1) (hk : Y=K*F)
    (hw : P=E*W) (hx : X=Y+1) (hp : X<P) (hi : P≤Y+4*E) (hf : 0<F) (hk' : 0<K)
    (hl : 50000*L 2 ≤ L X) (hk₁ : X^1667<K^7500)
    (hs : ∀ z : ℕ, z ∣ P → 40*L (radical z) < 40*L (Nat.gcd z Y)+7*L X) :
    (radical E)^40 < K^40*X^7 ∧ (Squarefree E → X^33 < K^80) ∧
    (radical P)^1000 < X^953 ∧
    (K≠W → (radical E*radical W)^25 < X^24) := by
  obtain ⟨he₁,he₂,hw₁,hp₁,hg₁,hg₂⟩ := endpoint he hk hw hx hp hi hf hk'
  have h₂ := lpos (by decide : 1 < (2:ℕ))
  have he' : 0<E := by omega
  have hx' : 0<X := by omega
  have hp' : 0<P := by omega
  have hw' : 0<W := Nat.pos_of_mul_pos_left (show 0<E*W by omega)
  have h₄ : L 4=2*L 2 := by simpa using lpow 2 2
  have h₈ : L 8=3*L 2 := by simpa using lpow 2 3
  have he₃ := lmono hx' he₁
  have he₄ := lmono (Nat.mul_pos hk' he') he₂
  have hw₂ := lmono hw' hw₁
  have hp₂ := lmono (Nat.gcd_pos_of_pos_left _ hp') hp₁
  have hg₃ := lmono (Nat.gcd_pos_of_pos_left _ he') (Nat.le_of_dvd hk' hg₁)
  have hk₂ := lmono (pow_pos hx' 1667) hk₁.le
  rw [lmul hk' he'] at he₃
  rw [lmul hk' he',lmul (by decide) hx'] at he₄
  rw [lmul (by decide) hk',h₈] at hw₂
  rw [lmul (by decide) he',h₄] at hp₂
  rw [lpow,lpow] at hk₂
  norm_num at hk₂
  have he₅ := hs E (by rw [hw]; exact dvd_mul_right ..)
  have hp₃ := hs P dvd_rfl
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have h' := lmono (show 0<K^40*X^7 by positivity) h
    rw [lmul (by positivity) (by positivity),lpow,lpow,lpow] at h'
    norm_num at h'
    linarith only [h',he₅,hg₃]
  · intro hs'
    rw [show radical E=E from Nat.prod_primeFactors_of_squarefree hs'] at he₅
    apply transfer hk'
    norm_num
    linarith only [he₃,he₅,hg₃]
  · apply transfer hx'
    norm_num
    linarith only [hp₃,hp₂,he₄,hk₂,hl,h₂]
  intro hne
  have hg₄ := off_diagonal he hk hw hx hp hi hne hg₂
  have hg' := Nat.gcd_pos_of_pos_left W he'
  have hg₅ := lmono (Nat.mul_pos (Nat.gcd_pos_of_pos_left Y hg') he') hg₄
  rw [lmul (Nat.gcd_pos_of_pos_left Y hg') he',lmul (by decide) (by omega),h₄] at hg₅
  have hg₆ := hs (Nat.gcd E W) ((Nat.gcd_dvd_left ..).trans
    (show E ∣ P by rw [hw]; exact dvd_mul_right ..))
  have hr₁ : radical (Nat.gcd E W) * radical P = radical E * radical W := by
    rw [hw]
    exact Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul E W id
  have hr₂ := congrArg L hr₁
  rw [lmul (rad_pos hg') (rad_pos hp'),lmul (rad_pos he') (rad_pos hw')] at hr₂
  apply transfer hx'
  rw [lmul (rad_pos he') (rad_pos hw')]
  norm_num
  rcases le_total K E with h|h
  · rw [max_eq_right h] at hg₅
    linarith only [he₅,hg₃,hp₃,hp₂,hg₅,hg₆,hr₂,hw₂,rad_le hw',he₄,hl,h₂]
  · rw [max_eq_left h] at hg₅
    have hg₇ := lmono hg' (Nat.gcd_le_left W he')
    linarith only [hp₃,hp₂,hg₅,hg₆,hr₂,rad_le hg',hg₇,he₄,hl,h₂]

end RadPair

/-- Small mass forces a large repeated part of a(p+1) and a higher lower
bound on K whenever the upper-half value is squarefree. -/
theorem radical_pair :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, p+1=2*q → q.Prime → p.Prime →
      a (p^2)=a (p^2-1)+1 →
      let K := a (p-1)/a (q-1)
      let W := a (p+1)/a q
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 20000000 ∨
        (radical (a q))^40 < K^40*(a p)^7 ∧
        (Squarefree (a q) → (a p)^33 < K^80) ∧
        (radical (a (p+1)))^1000 < (a p)^953 ∧
        (K≠W → (radical (a q)*radical W)^25 < (a p)^24) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [early_five,tiny_pair,h.eventually (eventually_ge_atTop (50000*L 2)),
    eventually_ge_atTop 20] with p h₀ h₁ hl hp₀ q hpq hq hp hu K W
  by_cases hm : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 20000000
  · exact .inl hm
  obtain ⟨H,hh,hb⟩ := (h₀ hp hu).resolve_left fun h' =>
    hm (h'.trans_le (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  have hk₁ : (a p)^1667<K^7500 := ((h₁ q hpq hq hp hu).resolve_left hm).2.1
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have he := OMA.A211384.prime_increment q (by omega) hq
  have hk : a (p-1)=K*a (q-1) := by
    have h₂ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
    rw [mul_comm K,Nat.mul_div_cancel' h₂]
  have hw : a (p+1)=a q*W := (Nat.mul_div_cancel' (term_dvd
    (show q ∣ p+1 by rw [hpq]; exact dvd_mul_left ..))).symm
  have hi : a (p+1)≤a (p-1)+4*a q := by
    have h₂ : a (p+1)≤a p+3*a q := by
      apply le_trans _ (Nat.add_le_add_left (half_pair_modulus hq) (a p))
      rw [←hpq,recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have h₃ := pos q hq.pos
    omega
  have hk' : 0<K := Nat.pos_of_mul_pos_right (show 0<K*a (q-1) from hk ▸ pos _ (by omega))
  have ht := term_dvd (show p+1 ∣ p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  have hl' : 50000*L 2≤L (a p) := le_trans (show 50000*L 2≤L p from hl)
    (lmono hp.pos (increasing.id_le p))
  refine .inr (RadPair.bounds he hk hw hx (increasing (by omega)) hi (pos _ (by omega)) hk'
    hl' hk₁ ?_)
  intro z hz
  have hz' := Nat.pos_of_dvd_of_pos hz (pos (p+1) (by omega))
  have h₂ := hh.radical_part hb (lt_of_lt_of_le (by omega : 1<p) (increasing.id_le p)) hz' (hz.trans ht)
  rwa [show a p-1=a (p-1) by omega] at h₂

#print axioms radical_pair

end A211384Bridge
