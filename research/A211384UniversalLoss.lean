import A211384UniversalFiber
import A211384ScaleEarlier

/-!
# Descent from the first product failure to a proper divisor

At a first failure i with deficits 0<u<b<G, the full lcm of all terms
a(j) at proper divisors j of i where Q_j(p)=Q_j(p−1) divides gcd(u,b).
This gcd multiplies the usual lower bound a(i) for ub. It also separates
b from u. In particular not every proper divisor can have equal quotients.

Write F(j)=a(j)/M(j). On either side separately, the first divisor
where a(j) fails to divide the multiplier still contributes M(j).
Thus F(j) has a nontrivial common divisor with the corresponding term.
This gives the product bound a(kp)≥a(k)a(p) for arbitrary p>0 if
a(p) is coprime to every F(j) for 2≤j≤max(2,⌊k/2⌋).
-/

namespace A211384Universal.Fiber
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000

variable {i j k p x y H : ℕ}

def loss (i x : ℕ) := a i-mult i x

theorem loss_lcm (hx : a x=a y+1) :
    a i ∣ (loss i x).lcm (loss i y) := by
  let L := (loss i x).lcm (loss i y)
  have ht (t : ℕ) : a i∣loss i t * a t := by
    rw [loss,Nat.sub_mul,←mult_eq]
    exact Nat.dvd_sub (dvd_mul_right ..) (term_dvd (dvd_mul_right ..))
  have h₀ : a i ∣ L*a x := (ht _).trans (mul_dvd_mul (Nat.dvd_lcm_left ..) dvd_rfl)
  have h₁ : a i ∣ L*a y := (ht _).trans (mul_dvd_mul (Nat.dvd_lcm_right ..) dvd_rfl)
  have h₂ := Nat.dvd_sub h₀ h₁
  rwa [hx,mul_add,mul_one,Nat.add_sub_cancel_left] at h₂

theorem loss_multiple (hx : a x=a y+1) (hd : H∣loss i x) (he : H∣loss i y) :
    H*a i ∣ loss i x*loss i y := by
  have h₀ := Nat.mul_dvd_mul (Nat.dvd_gcd hd he) (loss_lcm (i:=i) hx)
  rwa [Nat.gcd_mul_lcm] at h₀

theorem loss_bound (hp : 3≤p) (hp' : p.Prime) (h : Defect i p)
    (hd : H∣loss i p) (he : H∣loss i (p-1)) :
    let G := a i-a (i-1)
    H*a i ≤ (G-1-H)*(G-1) ∧ H < G ∧ H < M i := by
  intro G
  obtain ⟨hi,_,hu,hb,hl,_⟩ := h
  change 0<loss i p at hu
  change loss i p<loss i (p-1) at hb
  change loss i (p-1)<G at hl
  have h₀ := Nat.le_of_dvd (Nat.sub_pos_of_lt hb) (Nat.dvd_sub he hd)
  have h₁ := Nat.le_of_dvd (Nat.mul_pos hu (hu.trans hb))
    (loss_multiple (OMA.A211384.prime_increment p hp hp') hd he)
  have h₂ : 3≤ i := by
    by_contra! h'
    have h₃ : G=2 := by unfold G;rw [show i=2 by omega];decide +kernel
    omega
  have h₃ : G≤M i := greedy i h₂
  exact ⟨h₁.trans (Nat.mul_le_mul (by omega) (by omega)), by omega, by omega⟩

theorem loss_proper (hp : 3≤p) (hp' : p.Prime) (h : Defect i p) :
    ∃ j, j∣ i ∧ j< i ∧ mult j p ≠ mult j (p-1) := by
  by_contra! hh
  obtain ⟨hd,he⟩ := before_change (OMA.A211384.prime_increment _ hp hp') hp'.pos (by omega) hh
  have h₀ : M i∣a i := by
    apply Finset.lcm_dvd
    intro j hj
    exact term_dvd (Nat.mem_properDivisors.mp hj).1
  exact lt_irrefl _ (loss_bound hp hp' h (Nat.dvd_sub h₀ hd) (Nat.dvd_sub h₀ he)).2.2

theorem inherited_loss (hp : 3≤p) (hp' : p.Prime) (h : Defect i p)
    (hji : j∣ i) (hfix : ∀ t, t∣j → t<j → mult t p=mult t (p-1)) :
    let G := a i-a (i-1)
    M j*a i ≤ (G-1-M j)*(G-1) ∧ M j < G ∧ M j < M i := by
  obtain ⟨hd,he⟩ := before_change (OMA.A211384.prime_increment _ hp hp') hp'.pos
    (by omega) hfix
  have h₀ : M j∣a i := by
    apply Finset.lcm_dvd
    intro t ht
    exact term_dvd ((Nat.mem_properDivisors.mp ht).1.trans hji)
  exact loss_bound hp hp' h (Nat.dvd_sub h₀ (hd.trans (multiplier_dvd hp'.pos hji)))
    (Nat.dvd_sub h₀ (he.trans (multiplier_dvd (by omega) hji)))

theorem first_in_divisors (hi : 2≤ i) (hp : 0<p) (h : 0<loss i p)
    (hl : loss i p<M i) :
    ∃ j, 2≤j ∧ j∣ i ∧ j< i ∧ ¬a j∣mult j p ∧ M j∣mult i p ∧ M j∣mult j p := by
  classical
  have hs : ∃ j, j∣ i ∧ j< i ∧ ¬a j∣mult i p := by
    by_contra! hh
    have h₀ : M i∣mult i p := by
      apply Finset.lcm_dvd
      intro j hj
      exact hh j (Nat.mem_properDivisors.mp hj).1 (Nat.mem_properDivisors.mp hj).2
    have h₁ : M i∣a i := by
      apply Finset.lcm_dvd
      intro j hj
      exact term_dvd (Nat.mem_properDivisors.mp hj).1
    exact hl.not_ge (Nat.le_of_dvd h (Nat.dvd_sub h₁ h₀))
  let t := Nat.find hs
  have ht : t∣ i ∧ t< i ∧ ¬a t∣mult i p := Nat.find_spec hs
  have hs' : ∃ j, j∣ i ∧ j< i ∧ ¬a j∣mult j p :=
    ⟨t,ht.1,ht.2.1,fun hv => ht.2.2 (hv.trans (multiplier_dvd hp ht.1))⟩
  let j := Nat.find hs'
  have hj : j∣ i ∧ j< i ∧ ¬a j∣mult j p := Nat.find_spec hs'
  have hj' : 2≤j := by
    have h₀ := Nat.pos_of_dvd_of_pos hj.1 (show 0< i by omega)
    by_contra! h'
    exact hj.2.2 (by rw [show j=1 by omega,show a 1=1 by decide];exact one_dvd _)
  have h₀ : M j∣mult j p := by
    apply Finset.lcm_dvd
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := Nat.mem_properDivisors.mp hz
    have h₁ : a z∣mult z p := by
      by_contra! h'
      exact hz₂.not_ge (Nat.find_min' hs' ⟨hz₁.trans hj.1,hz₂.trans hj.2.1,h'⟩)
    exact h₁.trans (multiplier_dvd hp hz₁)
  exact ⟨j,hj',hj.1,hj.2.1,hj.2.2,h₀.trans (multiplier_dvd hp hj.1),h₀⟩

def greedyFactor (j : ℕ) := a j / M j

theorem basic_multiple (j : ℕ) : M j∣a j := by
  apply Finset.lcm_dvd
  intro d hd
  exact term_dvd (Nat.mem_properDivisors.mp hd).1

theorem first_overlap (hi : 2≤ i) (hp : 0<p) (h : 0<loss i p)
    (hl : loss i p<M i) :
    ∃ j, 2≤j ∧ j< i ∧ j∣ i ∧ ¬a j∣mult j p ∧
      M j∣mult j p ∧ ¬(greedyFactor j).Coprime (a p) := by
  obtain ⟨j,hj,hd,ht,hn,_,hm⟩ := first_in_divisors hi hp h hl
  refine ⟨j,hj,ht,hd,hn,hm,?_⟩
  intro hc
  have h₀ : M j*greedyFactor j = a j := Nat.mul_div_cancel' (basic_multiple j)
  have h₁ := term_dvd (dvd_mul_right j p)
  rw [mult_eq,←h₀,←Nat.mul_div_cancel' hm, mul_assoc] at h₁
  have h₂ := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_dvd_of_pos
    (basic_multiple j) (pos _ (by omega))) h₁
  apply hn
  rw [←h₀]
  exact (Nat.mul_dvd_mul_left (M j) (hc.dvd_of_dvd_mul_right h₂)).trans
    (by rw [Nat.mul_div_cancel' hm])

def Overlap (i x : ℕ) : Prop :=
  ∃ j, 2≤j ∧ j< i ∧ j∣ i ∧ ¬a j∣mult j x ∧
    M j∣mult j x ∧ ¬(greedyFactor j).Coprime (a x)

theorem both_overlap (hp : 3≤p) (h : Defect i p) :
    Overlap i p ∧ Overlap i (p-1) := by
  obtain ⟨hi,_,hu,hb,hl,_⟩ := h
  have h₂ : 3≤ i := by
    by_contra! h'
    rw [show i=2 by omega,show a 2=3 by decide,show a (2-1)=1 by decide] at hl
    rw [show i=2 by omega,show a 2=3 by decide] at hu hb
    omega
  have h₃ := greedy i h₂
  exact ⟨first_overlap hi (by omega) hu (hb.trans (hl.trans_le h₃)),
    first_overlap hi (by omega) (hu.trans hb) (hl.trans_le h₃)⟩

theorem overlap_source (hk : 3≤k) (hp : 3≤p) (hp' : p.Prime) (hl : k<p)
    (hh : 2≤a k-a (k-1)) (hg : mult k p*(a k-a (k-1))≤a k) :
    ∃ i, i< k ∧ Defect i p ∧ Overlap i p ∧ Overlap i (p-1) := by
  obtain ⟨i,hi,h⟩ := earlier_defect hk hp hp' hl hh hg
  exact ⟨i,hi,h,both_overlap hp h⟩

theorem overlap_gcd {i t : ℕ} (h : Overlap i t) :
    ∃ j r, 2≤j ∧ j< i ∧ j∣ i ∧ r.Prime ∧ r∣greedyFactor j ∧ r∣a t ∧ r∣M i := by
  obtain ⟨j,hj,hj',hd,_,_,hh⟩ := h
  have h₀ : (greedyFactor j).gcd (a t) ≠ 1 := hh
  obtain ⟨r,hr,hr'⟩ := Nat.exists_prime_and_dvd h₀
  obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hr'
  have h₃ : greedyFactor j∣a j := by
    nth_rw 1 [←Nat.mul_div_cancel' (basic_multiple j)]
    exact dvd_mul_left ..
  exact ⟨j,r,hj,hj',hd,hr,h₁,h₂,(h₁.trans h₃).trans
    (Finset.dvd_lcm (Nat.mem_properDivisors.mpr ⟨hd,hj'⟩))⟩

theorem split_primes (hp : 3≤p) (hp' : p.Prime) (h : Defect i p) :
    ∃ j k r s, 2≤j ∧ j< i ∧ j∣ i ∧ ¬j∣p-1 ∧ 2≤k ∧ k< i ∧ k∣ i ∧
      r.Prime ∧ s.Prime ∧ r≠s ∧
      r∣greedyFactor j ∧ r∣a p ∧ s∣greedyFactor k ∧ s∣a (p-1) ∧ r*s∣M i := by
  obtain ⟨h₀,h₁⟩ := both_overlap hp h
  obtain ⟨j,r,hj,hj',hd,hr,hr₀,hr₁,hr₂⟩ := overlap_gcd h₀
  obtain ⟨k,s,hk,hk',he,hs,hs₀,hs₁,hs₂⟩ := overlap_gcd h₁
  have hc : (a p).Coprime (a (p-1)) := by
    rw [OMA.A211384.prime_increment _ hp hp'];simp
  have h₂ := (hc.of_dvd_left hr₁).of_dvd_right hs₁
  have h₃ : r≠s := by
    rintro rfl
    exact hr.ne_one (Nat.eq_one_of_dvd_coprimes h₂ dvd_rfl dvd_rfl)
  have h₄ : ¬j∣p-1 := by
    intro hv
    have h₅ : greedyFactor j∣a j := by
      nth_rw 1 [←Nat.mul_div_cancel' (basic_multiple j)]
      exact dvd_mul_left ..
    exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hc hr₁
      ((hr₀.trans h₅).trans (term_dvd hv)))
  exact ⟨j,k,r,s,hj,hj',hd,h₄,hk,hk',he,hr,hs,h₃,hr₀,hr₁,hs₀,hs₁,
    h₂.mul_dvd_of_dvd_of_dvd hr₂ hs₂⟩

theorem first_loss (hp : 3≤p) (hp' : p.Prime) (hl : k<p)
    (hg : mult k p<a k) :
    ∃ i, i≤k ∧ Defect i p ∧ ∀ j, j< i → a j≤mult j p := by
  have h : ∃ i, mult i p<a i := ⟨k,hg⟩
  let i := Nat.find h
  have hi : mult i p<a i := Nat.find_spec h
  have hi' : i≤k := Nat.find_min' h hg
  have hi'' : 2≤ i := by
    by_contra! h'
    have := mult_lower hp'.pos i
    interval_cases i
    · rw [show a 0=0 by decide] at hi;omega
    rw [show a 1=1 by decide] at hi;omega
  have ha : ∀ j, j< i → a j≤mult j p := by
    intro j hj
    by_contra! h'
    exact hj.not_ge (Nat.find_min' h h')
  obtain ⟨hu,hb,h₁,hd,_⟩ := first_defect hi'' hp hp' (by omega) hi (ha _ (by omega))
  have h₂ := Nat.le_of_dvd (Nat.mul_pos hu (hu.trans hb)) hd
  refine ⟨i,hi',⟨hi'',ha _ (by omega),hu,hb,h₁,hd,?_,fun q t hq ht =>
    first_power hi'' hp hp' (by omega) hi (ha _ (by omega)) hq ht⟩,ha⟩
  rw [sq]
  exact h₂.trans_lt ((Nat.mul_lt_mul_of_pos_right hb (hu.trans hb)).trans
    (Nat.mul_self_lt_mul_self_iff.mpr h₁))

theorem any_product (hp : 0<p) (hs : 3≤mult 2 p)
    (h : ∀ j, 2≤j → 2*j≤k → (greedyFactor j).Coprime (a p)) :
    a k*a p ≤ a (k*p) := by
  rw [mult_eq]
  apply Nat.mul_le_mul_right
  by_contra! he
  have t : ∃ i, mult i p<a i := ⟨k,he⟩
  let i := Nat.find t
  have hi : i≤k := Nat.find_min' t he
  have ht : mult i p<a i := Nat.find_spec t
  have hi' : 3≤ i := by
    by_contra! h'
    have := mult_lower hp i
    interval_cases i
    · rw [show a 0=0 by decide] at ht;omega
    · rw [show a 1=1 by decide] at ht;omega
    rw [show a 2=3 by decide] at ht;omega
  have h₀ : a (i-1)≤mult (i-1) p := by
    by_contra! h'
    have h₁ : i≤ i-1 := Nat.find_min' t h'
    omega
  have h₁ : mult (i-1) p< mult i p :=
    mult_increasing hp (show i-1< i by omega)
  have h₂ := greedy i hi'
  have h₃ : loss i p<M i := by unfold loss;omega
  obtain ⟨j,hj,hj',hd,_,_,hc⟩ := first_overlap (by omega) hp (Nat.sub_pos_of_lt ht) h₃
  apply hc (h j hj _)
  obtain ⟨u,hu⟩ := hd
  have hu' : 2≤u := by
    by_contra! h'
    interval_cases u <;> simp_all
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ hu').trans (by omega)

theorem product_of_greedy (hp : 0<p)
    (h : ∀ j, 2≤j → 2*j≤max 4 k → (greedyFactor j).Coprime (a p)) :
    a k*a p ≤ a (k*p) := by
  have h₀ := h 2 (by decide) (by omega)
  have h₁ : (3:ℕ).Coprime (a p) := by
    rwa [show greedyFactor 2=3 by decide +kernel] at h₀
  have h₂ := term_dvd (dvd_mul_right 2 p)
  rw [show a 2=3 by decide,mult_eq] at h₂
  have h₃ := Nat.le_of_dvd
    ((by decide : 0<2).trans_le (mult_lower (by omega : 0<p) _))
    (h₁.dvd_of_dvd_mul_right h₂)
  exact any_product (by omega) h₃ (fun j hj hj' => h j hj (by omega))

theorem product_of_coprime (hp : 3≤p) (hp' : p.Prime) (hl : k<p)
    (h : ∀ j, 2≤j → 2*j≤k → (greedyFactor j).Coprime (a p) ∨ j∣p-1) :
    a k*a p ≤ a (k*p) := by
  rw [mult_eq]
  apply Nat.mul_le_mul_right
  by_contra! he
  obtain ⟨i,hi,hd,_⟩ := first_loss hp hp' hl he
  obtain ⟨⟨j,hj,hj',hd,_,_,hc⟩,_⟩ := both_overlap hp hd
  have h₂ : 2*j≤k := by
    obtain ⟨t,ht⟩ := hd
    have h₁ : 2≤t := by
      by_contra! h'
      interval_cases t <;> simp_all
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ h₁).trans (by omega)
  apply hc
  have h₃ : (a (p-1)).Coprime (a p) := by
    rw [OMA.A211384.prime_increment _ hp hp'];simp
  exact h₃.of_dvd_left ((show greedyFactor j∣a j by
    nth_rw 1 [←Nat.mul_div_cancel' (basic_multiple j)]
    exact dvd_mul_left ..).trans (term_dvd ((h j hj h₂).resolve_left hc)))

theorem proper_gap (hk : 2≤k) (hp : 3≤p) (hp' : p.Prime) (hl : k<p)
    (hh : 2≤a k-a (k-1)) (hg : mult k p*(a k-a (k-1))≤a k) :
    ∃ i j, i< k ∧ Defect i p ∧ 2≤j ∧ j< i ∧ j∣ i ∧ ¬j∣p-1 ∧
      ¬(greedyFactor j).Coprime (a p) ∧ a j+M j≤mult j p ∧
      i/j*(a j+M j)<a i ∧ Overlap i (p-1) := by
  obtain ⟨z,hz,hz'⟩ := earlier_defect (show 3≤k by
    by_contra! h
    have hk' : k=2 := by omega
    rw [hk',show a 2=3 by decide,show a (2-1)=1 by decide] at hg
    have := mult_lower hp'.pos 2
    omega) hp hp' hl hh hg
  obtain ⟨i,hi',h,ha⟩ := first_loss hp hp' (hz.trans hl) (Nat.lt_of_sub_pos hz'.2.2.1)
  have hi := hi'.trans_lt hz
  obtain ⟨⟨j,hj,hj',hd,hn,hm,hc⟩,h'⟩ := both_overlap hp h
  have h₀ := ha j hj'
  have h₁ : a j< mult j p := lt_of_le_of_ne h₀ (fun he => hn (he ▸ dvd_rfl))
  have h₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁)
    (Nat.dvd_sub hm (basic_multiple j))
  have h₃ : a j+M j≤mult j p := by omega
  have h₄ := (Nat.mul_le_mul_left (i/j) h₃).trans
    (propagate hp'.pos (by omega) hd)
  have h₅ : ¬j∣p-1 := by
    intro he
    have h₆ : (a (p-1)).Coprime (a p) := by
      rw [OMA.A211384.prime_increment _ hp hp'];simp
    apply hc
    exact h₆.of_dvd_left ((show greedyFactor j∣a j by
      nth_rw 1 [←Nat.mul_div_cancel' (basic_multiple j)]
      exact dvd_mul_left ..).trans (term_dvd he))
  exact ⟨i,j,hi,h,hj,hj',hd,h₅,hc,h₃,h₄.trans_lt (Nat.lt_of_sub_pos h.2.2.1),h'⟩

/-- Conditions on earlier terms only. The multiplier Q_j(p) does not occur. -/
def Possible (i p : ℕ) : Prop :=
  let g := a i-a (i-1)
  a i<g^2 ∧ (∀ q t, q.Prime → q^t∣a i → q^t<g) ∧
    (∃ j, 3≤j ∧ j< i ∧ j∣ i ∧ ¬j∣p-1 ∧ ¬(greedyFactor j).Coprime (a p) ∧
      i/j*(a j+M j)<a i) ∧
    ∃ r s, r.Prime ∧ s.Prime ∧ r≠s ∧ r∣a p ∧ s∣a (p-1) ∧ r*s∣M i

theorem possible_source (hk : 2≤k) (hp : 3≤p) (hp' : p.Prime) (hl : k<p)
    (hh : 2≤a k-a (k-1)) (hg : mult k p*(a k-a (k-1))≤a k) :
    ∃ i, 6≤ i ∧ i< k ∧ Possible i p := by
  obtain ⟨i,j,hi,h,hj,hj',hd,hn,hc,_,hb,_⟩ := proper_gap hk hp hp' hl hh hg
  obtain ⟨_,_,r,s,_,_,_,_,_,_,_,hr,hs,hrs,_,hr',_,hs',hm⟩ := split_primes hp hp' h
  obtain ⟨_,_,_,_,_,_,ha,hq⟩ := h
  have hj₀ : 3≤j := by
    obtain ⟨u,hu⟩ := hp'.odd_of_ne_two (by omega)
    by_contra! h'
    exact hn (by rw [show j=2 by omega,hu,Nat.add_sub_cancel];exact dvd_mul_right ..)
  have h₀ : 6≤ i := by
    obtain ⟨t,ht⟩ := hd
    have h₁ : 2≤t := by
      by_contra! h'
      interval_cases t <;> simp_all
    have := Nat.mul_le_mul hj₀ h₁
    omega
  exact ⟨i,h₀,hi,ha,hq,⟨j,hj₀,hj',hd,hn,hc,hb⟩,r,s,hr,hs,hrs,hr',hs',hm⟩

theorem proper_descent {h C : ℕ}
    (hu : Bad (k*p)) (hk : 26≤k) (hc : ¬k.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : k<p)
    (hy : h∣a (k-1)) (hz : h∣a (p-1)) (hn : h∣a (k*p-1))
    (hc' : 0<C) (hv : a k∣C*mult k p)
    (hs : C*mult k p*(a k-a (k-1))<a k*(C+h))
    (ht : ∀ i, 6≤ i → i< k → ¬Possible i p) :
    Bad k ∧ Earlier (k*p) := by
  have hg := (offset_split hu (by omega) hp hp' hy hz hn hc' hv).resolve_right hs.not_ge
  have h₀ := increasing (show k-1< k by omega)
  have h₁ : a k=a (k-1)+1 := by
    by_contra! h
    obtain ⟨i,hi,hi',hposs⟩ := possible_source (by omega) hp hp' hl (by omega) hg
    exact ht _ hi hi' hposs
  have hb : Bad k := ⟨by omega,hc,by omega,by omega,h₁⟩
  have ht : k< k*p := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1<p by omega) (show 0< k by omega)
  exact ⟨hb,k,ht,hb⟩

end A211384Universal.Fiber
#print axioms A211384Universal.Fiber.product_of_greedy
#print axioms A211384Universal.Fiber.any_product
#print axioms A211384Universal.Fiber.product_of_coprime
#print axioms A211384Universal.Fiber.loss_multiple
#print axioms A211384Universal.Fiber.inherited_loss
#print axioms A211384Universal.Fiber.overlap_source
#print axioms A211384Universal.Fiber.split_primes
#print axioms A211384Universal.Fiber.proper_gap
#print axioms A211384Universal.Fiber.possible_source
#print axioms A211384Universal.Fiber.proper_descent
