import A211384ABCDiagonalPair
import A211384ABCOuterProduct

/-!
# Earlier repetitions coming from sixth powers

The excess z/rad(z) records only the primes repeated within z.
For a divisor of the upper twist, the squarefree old part can
supply no such repetition. Outside XY only the exact sixth powers
and the small residual can supply it.
-/

namespace A211384ABC
open A211384Bridge Filter Finset OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000000000000

def excess (z : ℕ) := z/radical z

def repeatedSixth (T S z : ℕ) := sixthProduct T S (excess z)

theorem excess_pos {z : ℕ} (hz : 0<z) : 0<excess z :=
  Nat.div_pos (Nat.le_of_dvd hz (rad_dvd z)) (rad_pos hz)

theorem excess_mul (z : ℕ) : excess z * radical z=z :=
  Nat.div_mul_cancel (rad_dvd z)

theorem excess_dvd (z : ℕ) : excess z ∣ z := Nat.div_dvd_of_dvd (rad_dvd z)

theorem excess_iff {z r : ℕ} (hp : r.Prime) : r ∣ excess z ↔ r^2 ∣ z := by
  by_cases hz : z=0
  · simp [hz,excess]
  constructor
  · intro h
    have h₀ : r ∣ radical z := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp,h.trans (excess_dvd _),hz⟩)
    rw [sq]
    exact (Nat.mul_dvd_mul h h₀).trans (dvd_of_eq (excess_mul z))
  intro h
  have h₀ : Squarefree (radical z) := by
    change Squarefree (∏ t ∈ z.primeFactors, t)
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
      fun _ hp => (Nat.prime_of_mem_primeFactors hp).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  by_contra hn
  have h₁ := ((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_left
    (h.trans (dvd_of_eq (excess_mul z).symm))
  rw [sq] at h₁
  exact hp.not_isUnit (h₀ r h₁)

theorem repeatedSixth_eq {T S z : ℕ} :
    repeatedSixth T S z = ∏ r ∈ (outside T S).filter
      (fun r => r^2 ∣ z ∧ T.factorization r = 6), r := by
  unfold repeatedSixth sixthProduct exactSix
  congr 1
  ext r
  simp only [mem_filter]
  by_cases h : r ∈ outside T S
  · rw [excess_iff (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1)]
  simp [h]

private theorem cancel_squarefree {G z B : ℕ} (hz : 0<z)
    (hs : Squarefree G) (hd : z ∣ G*B) : excess z ∣ B := by
  let g := z.gcd G
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hz
  have hd₀ : g ∣ z := Nat.gcd_dvd_left ..
  have hg' : g ∣ radical z := by
    unfold g
    rw [←Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd (Nat.gcd_dvd_right z G))]
    exact Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono hd₀ hz.ne')
  have hd₁ : z/g ∣ B := by
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [Nat.mul_div_cancel' hd₀,←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
    exact hd
  apply dvd_trans _ hd₁
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' hd₀,mul_comm]
  exact (Nat.mul_dvd_mul dvd_rfl hg').trans (dvd_of_eq (excess_mul z))

private theorem no_old {T S G R z : ℕ} (hz : 0<z) (hs : 0<S) (hG : G ∣ S)
    (hg : Squarefree G) (hr : 0<R)
    (ht : T = S * (G * (∏ r ∈ outside T S \ light T S 5, r)^6 * R))
    (hd : z ∣ G * (∏ r ∈ outside T S \ light T S 5, r)^6 * R) :
    excess z ∣ repeatedSixth T S z ^ 6 * R^8 := by
  let P := ∏ r ∈ outside T S \ light T S 5, r
  have hP : P.Coprime S := by
    apply Nat.Coprime.prod_left
    intro r h
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1
    have hp := Nat.prime_of_mem_primeFactors h₁
    exact hp.coprime_iff_not_dvd.mpr fun hd => h₂ (Nat.mem_primeFactors.mpr ⟨hp,hd,hs.ne'⟩)
  have h₁ : excess z ∣ P^6*R := cancel_squarefree hz hg (by rw [←mul_assoc];exact hd)
  let W := (excess z).gcd (P^6)
  have hw : 0<W := Nat.gcd_pos_of_pos_left _ (excess_pos hz)
  have hw₀ : W ∣ excess z := Nat.gcd_dvd_left ..
  have hw₁ : W ∣ P^6 := Nat.gcd_dvd_right ..
  have hw₂ : (excess z)/W ∣ R := by
    apply (Nat.coprime_div_gcd_div_gcd hw).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hw
    rw [Nat.mul_div_cancel' hw₀,←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
    exact h₁
  have hw₃ : W.gcd G=1 := ((hP.pow_left 6).of_dvd_left hw₁ |>.of_dvd_right hG).gcd_eq_one
  have hw₄ : W ∣ (sixthProduct T S W * R)^6 * R := by
    simpa [hw₃] using sixth_cover_dvd hw hs hG hr ht (hw₀.trans ((excess_dvd z).trans hd))
  have hw₅ : sixthProduct T S W ∣ repeatedSixth T S z := by
    unfold repeatedSixth sixthProduct
    apply Finset.prod_dvd_prod_of_subset
    intro r h
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨h₁,h₂.trans hw₀,h₃⟩
  have hw₆ : W ∣ (repeatedSixth T S z * R)^6 * R :=
    hw₄.trans (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (Nat.mul_dvd_mul hw₅ dvd_rfl) _) dvd_rfl)
  have h₂ := Nat.mul_dvd_mul hw₆ hw₂
  rw [Nat.mul_div_cancel' hw₀,mul_pow] at h₂
  exact h₂.trans (dvd_of_eq (by ring))


theorem upper_excess {A B X Y H z : ℕ} (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/10000000000000) : ℝ) ≤ L X)
    (hl : 25000000000000*L 2≤L X) (hm : ¬A < mass (A*B) (X*Y) 5 ^ 10000000000000)
    (hz : 0<z) (hd : z ∣ X*H+1) :
    ∃ R : ℕ, 0<R ∧ R^1000000000<H ∧
      excess z ∣ repeatedSixth (A*B) (X*Y) z^6*R^8 := by
  let U := Y*H+1
  let V := X*H+1
  let S := X*Y
  let G := radical (S.gcd (U*V))
  have hs := Nat.mul_pos (show 0<X by omega) hy
  have hg : G ∣ S := (rad_dvd _).trans (Nat.gcd_dvd_left ..)
  have hG : Squarefree G := by
    change Squarefree (∏ t ∈ (S.gcd (U*V)).primeFactors, t)
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
      fun _ hp => (Nat.prime_of_mem_primeFactors hp).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  obtain ⟨R,D,_,hr,hd₀,he,_,hR⟩ := fine_residual hx hy hh ha hb ht hl hm
  have he' := (show A*B=S*(U*V) by unfold S U V;rw [ha,hb];ring).trans
    (congrArg (S*·) he)
  exact ⟨R,hr,lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right R hd₀) _) hR,
    no_old hz hs hg hG hr he' (hd.trans ((dvd_mul_left V U).trans (dvd_of_eq he)))⟩

theorem repeated_upper {A B X Y H E : ℕ} (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/10000000000000) : ℝ) ≤ L X)
    (hl : 25000000000000*L 2≤L X) (hm : ¬A < mass (A*B) (X*Y) 5 ^ 10000000000000)
    (he : 0<E) (hd : E ∣ X*H+1)
    (h₁ : (radical E)^100000000 < E^99999999) (h₂ : X≤4*E^2)
    (h₃ : 299*L H≤100*L X) :
    H < repeatedSixth (A*B) (X*Y) E ^ 1000000000 := by
  obtain ⟨R,hr,hr',hrd⟩ := upper_excess hx hy hh ha hb ht hl hm he hd
  let C := repeatedSixth (A*B) (X*Y) E
  have hc : 0<C := sixth_pos ..
  have h₀ := lmono (excess_pos he) (Nat.le_of_dvd (Nat.mul_pos (pow_pos hc 6) (pow_pos hr 8)) hrd)
  have h₄ := lmono (pow_pos (rad_pos he) 100000000) h₁.le
  have h₅ := lmono (show 0<X by omega) h₂
  have h₆ := lmono (pow_pos hr _) hr'.le
  have h₇ := lmul (excess_pos he) (rad_pos he)
  by_contra! h
  have h₈ := lmono (pow_pos hc _) h
  rw [lmul (pow_pos hc 6) (pow_pos hr 8),lpow,lpow] at h₀
  rw [lpow,lpow] at h₄
  rw [lmul (by decide) (by positivity),show L 4=2*L 2 by simpa using lpow 2 2,lpow] at h₅
  rw [lpow] at h₆ h₈
  rw [excess_mul] at h₇
  norm_num at h₀ h₄ h₅ h₆ h₈
  linarith only [h₀,h₄,h₅,h₆,h₇,h₈,h₃,hl,lpos hh]

theorem diagonal_six :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, q.Prime → p+1=2*q → a (p-1)/a (q-1)=a (p+1)/a q →
      let X := a p
      let Y := a (p-1)
      let H := (a (p^2)-X)/(X*Y)
      let T := a (p^2)*a (p^2-1)
      a (p^2) < mass T (X*Y) 5 ^ 10000000000000 ∨
        H < repeatedSixth T (X*Y) (a q)^1000000000 := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [uniform_scale,diagonal_repeated,eventually_ge_atTop 20,
    h.eventually (eventually_ge_atTop (heightThreshold (1/10000000000000) : ℝ)),
    h.eventually (eventually_ge_atTop (25000000000000*L 2))]
    with p ho hd hp₀ ht hl hp hu q hq hpq hw X Y H T
  by_cases hm : a (p^2) < mass T (X*Y) 5 ^ 10000000000000
  · exact .inl hm
  obtain ⟨N,D,Q,f,I,c,hn,hn',_,_,_,hx,ha,hb,hxl,_⟩ := (ho hp hu).resolve_left hm
  have hh : 1<H := lt_of_lt_of_le (show 1<N by omega)
    ((Nat.le_self_pow (by decide) N).trans hn')
  have h₁ := lmono hp.pos (increasing.id_le p)
  have h₂ := (hd hp hu q hq hpq hw).resolve_left hm
  have h₃ : 299*L H≤100*L X := by
    have h₄ := lmono (pow_pos (show 0<H by omega) 3) hxl
    have h₅ := lmono (pow_pos (show 0<N by omega) 100000000) hn'
    rw [lpow,lmul (by omega) (pos p hp.pos)] at h₄
    rw [lpow] at h₅
    norm_num at h₄ h₅
    change 3*L H≤L N+L X at h₄
    change 100000000*L N≤L H at h₅
    linarith only [h₄,h₅,lpos hh]
  let K := a (p-1)/a (q-1)
  have he := OMA.A211384.prime_increment q (by omega) hq
  have hk : a (p-1)=K*a (q-1) := by
    rw [mul_comm K,Nat.mul_div_cancel' (term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩))]
  have hkp : 0<K := Nat.pos_of_mul_pos_right (show 0<K*a (q-1) from hk ▸ pos _ (by omega))
  have hw' : a (p+1)=K*a q := by
    unfold K
    rw [hw,Nat.div_mul_cancel (term_dvd (show q ∣ p+1 by rw [hpq];exact dvd_mul_left ..))]
  have hke : X≤4*(a q)^2 := by
    have h₀ : a (p+1)≤a p+3*a q := by
      apply le_trans _ (Nat.add_le_add_left (half_pair_modulus hq) (a p))
      rw [←hpq,recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have h₄ : a (p+1)=a (p-1)+K := by rw [hw',he,mul_add,mul_one,hk]
    have h₅ : X=Y+1 := hx
    have h₆ := pos q hq.pos
    have h₇ : K≤4*a q := by omega
    apply (show X≤K*a q by omega).trans
    rw [sq,←mul_assoc]
    exact Nat.mul_le_mul_right _ h₇
  have hev : a q ∣ X*H+1 := by
    have h₀ := term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
    change a (p^2-1)=a (p-1)*(X*H+1) at hb
    rw [hw',hb,hk,mul_assoc] at h₀
    have h₁ : (a q).Coprime (a (q-1)) := by
      rw [he,Nat.coprime_self_add_left]
      exact Nat.coprime_one_left _
    exact h₁.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hkp h₀)
  exact .inr (repeated_upper hx (pos _ (by omega)) hh ha hb (ht.trans h₁) (hl.trans h₁)
    hm (pos q hq.pos) hev h₂ hke h₃)

#print axioms diagonal_six

end A211384ABC
