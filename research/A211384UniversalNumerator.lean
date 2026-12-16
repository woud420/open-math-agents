import A211384DilationHalf

/-!
# Divisibility of a reduced ratio at a first failure

Let B be the numerator of a(x)a(y)/(P a(xy)) in lowest terms.
If P a(xy)<a(x)a(y) for the first time in its rectangle then B exceeds
both final greedy factors F(t)=a(t)/M(t). More strongly, for each
coordinate x there is a proper divisor d and a nontrivial common divisor
of B and F(d). In fact B/gcd(B,a(x)/a(d)) is a nontrivial divisor
of F(d). The prime power that is missing from P Q_d(y) remains absent
from P Q_x(y). The conditions in RatioCandidate involve only terms up
to max(x,y).
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y d P H : ℕ}

def numerator (x y P : ℕ) := missing (a x*a y) (P*a (x*y))

theorem numerator_swap (x y P : ℕ) : numerator x y P=numerator y x P := by
  rw [numerator,numerator,mul_comm x y,mul_comm (a x)]

theorem numerator_lift (hx : 0<x) (hy : 0<y) :
    numerator x y P∣H ↔ a x∣P*mult x y*H := by
  rw [numerator,←lift_iff (Nat.mul_pos (pos _ hx) (pos _ hy)),mult_eq x y,
    ←mul_assoc,mul_right_comm _ (a y),Nat.mul_dvd_mul_iff_right (pos _ hy)]

theorem numerator_eq (hx : 0<x) (hy : 0<y) :
    numerator x y P=missing (a x) (P*mult x y) := by
  exact Nat.dvd_antisymm ((numerator_lift hx hy).mpr ((lift_iff (pos _ hx)).mpr dvd_rfl))
    ((lift_iff (pos _ hx)).mp ((numerator_lift hx hy).mp dvd_rfl))

theorem numerator_common (hx : 0<x) (hy : 0<y) :
    numerator x y P∣(a x).gcd (a y) := by
  refine Nat.dvd_gcd ((numerator_lift hx hy).mpr (dvd_mul_left ..)) ?_
  rw [numerator_swap]
  exact (numerator_lift hy hx).mpr (dvd_mul_left ..)

theorem Threshold.numerator_size (h : Threshold x y P) (hp : 1<P) :
    a x/M x < numerator x y P := by
  have h₀ := (h.dropAt hp).composite.1
  have h₁ := (h.deficit hp.le).1
  have h₂ := (h.deficit hp.le).2.trans (greedy x h₀)
  have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt h.mult_bound)
    (Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
  have h₄ : (a x).gcd (P*mult x y)<M x := by omega
  apply Nat.lt_of_mul_lt_mul_right (a:=M x)
  rw [Nat.div_mul_cancel (all_mod_dvd x)]
  have h₅ := Nat.mul_lt_mul_of_pos_left h₄
    (missing_pos (P*mult x y) (pos _ h.left))
  rw [numerator_eq h.left h.right,missing]
  rwa [missing,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)] at h₅

theorem Threshold.final_loss (h : Threshold x y P) (hp : 1<P) :
    ¬ M x∣P*mult x y := by
  intro hd
  have h₀ := (numerator_lift h.left h.right).mpr
    (show a x∣P*mult x y*(a x/M x) by
      exact (dvd_of_eq (Nat.mul_div_cancel' (all_mod_dvd x)).symm).trans
        (Nat.mul_dvd_mul_right hd _))
  have h₁ := Nat.div_pos (Nat.le_of_dvd (pos _ h.left) (all_mod_dvd x))
    (all_mod_pos h.left)
  exact (h.numerator_size hp).not_ge (Nat.le_of_dvd h₁ h₀)

structure FinalLoss (d x y P : ℕ) : Prop where
  lower : 2≤d
  proper : d<x
  divides : d∣x
  earlier : M d∣P*mult x y
  missed : ¬a d∣P*mult x y

theorem Threshold.locate (h : Threshold x y P) (hp : 1<P) :
    ∃ d, FinalLoss d x y P := by
  classical
  have hs : ∃ d, d∣x ∧ d<x ∧ ¬a d∣P*mult x y := by
    by_contra! he
    apply h.final_loss hp
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hi
    exact he i hd hl
  let d := Nat.find hs
  have hd : d∣x ∧ d<x ∧ ¬a d∣P*mult x y := Nat.find_spec hs
  have hd' := Nat.pos_of_dvd_of_pos hd.1 h.left
  have h₀ : 2≤d := by
    by_contra! h'
    exact hd.2.2 (by rw [show d=1 by omega,show a 1=1 by decide];exact one_dvd _)
  refine ⟨d,h₀,hd.2.1,hd.1,?_,hd.2.2⟩
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨h₁,h₂⟩ := Nat.mem_properDivisors.mp hi
  by_contra! h'
  exact h₂.not_ge (Nat.find_min' hs ⟨h₁.trans hd.1,h₂.trans hd.2.1,h'⟩)

theorem FinalLoss.witness (h : FinalLoss d x y P) (hx : 0<x) (hy : 0<y) :
    ∃ r, r.Prime ∧ r∣a d/M d ∧ r∣numerator x y P ∧ r∣a y := by
  have hd := h.lower
  have h₀ := (numerator_lift (P:=P) hx hy).mp dvd_rfl
  have h₁ := (term_dvd h.divides).trans h₀
  have h₂ := all_mod_pos (show 0<d by omega)
  have h₃ : a d/M d∣P*mult x y/M d*numerator x y P := by
    apply Nat.dvd_of_mul_dvd_mul_left h₂
    rw [←mul_assoc,Nat.mul_div_cancel' h.earlier,Nat.mul_div_cancel' (all_mod_dvd d)]
    exact h₁
  have h₄ : (a d/M d).gcd (numerator x y P)≠1 := by
    intro hc
    have h₅ := (Nat.coprime_iff_gcd_eq_one.mpr hc).dvd_of_dvd_mul_right h₃
    have h₆ := Nat.mul_dvd_mul_left (M d) h₅
    rw [Nat.mul_div_cancel' (all_mod_dvd d),Nat.mul_div_cancel' h.earlier] at h₆
    exact h.missed h₆
  obtain ⟨r,hr,h₅⟩ := Nat.exists_prime_and_dvd h₄
  obtain ⟨h₆,h₇⟩ := Nat.dvd_gcd_iff.mp h₅
  exact ⟨r,hr,h₆,h₇,h₇.trans ((numerator_common hx hy).trans (Nat.gcd_dvd_right ..))⟩

theorem FinalLoss.mult_loss (h : FinalLoss d x y P) (hy : 0<y) :
    ¬a d∣P*mult d y ∧ ¬a d∣P*mult d (x/d*y) := by
  constructor
  · intro hh
    exact h.missed (hh.trans (Nat.mul_dvd_mul_left _ (multiplier_dvd hy h.divides)))
  intro hh
  apply h.missed
  have h₀ : mult d (x/d*y)∣mult x y := by
    apply Nat.dvd_of_mul_dvd_mul_right (pos _ hy)
    rw [←mult_eq]
    have h₁ : d*(x/d*y)=x*y := by rw [←mul_assoc,Nat.mul_div_cancel' h.divides]
    conv_rhs => rw [←h₁,mult_eq d]
    exact Nat.mul_dvd_mul_left _ (term_dvd (dvd_mul_left ..))
  exact hh.trans (Nat.mul_dvd_mul_left _ h₀)

theorem FinalLoss.reduced (h : FinalLoss d x y P) (hx : 0<x) (hy : 0<y) :
    ¬numerator x y P ∣ mult (x/d) d := by
  intro hh
  have h₀ := (numerator_lift hx hy).mp hh
  have h₁ := mult_eq (x/d) d
  rw [Nat.div_mul_cancel h.divides] at h₁
  rw [h₁,mul_comm (mult (x/d) d)] at h₀
  have hd := h.lower
  have h₂ := Nat.pos_of_mul_pos_right (h₁ ▸ pos _ hx : 0<mult (x/d) d*a d)
  exact h.missed (Nat.dvd_of_mul_dvd_mul_right h₂ h₀)

theorem FinalLoss.ratio_factor (h : FinalLoss d x y P) (hx : 0<x) (hy : 0<y) :
    let R := missing (numerator x y P) (mult (x/d) d)
    1<R ∧ R∣a d/M d := by
  intro R
  have hb : 0<numerator x y P := missing_pos _ (Nat.mul_pos (pos _ hx) (pos _ hy))
  have hr : 0<R := missing_pos _ hb
  constructor
  · by_contra! h'
    have hr₁ : R∣1 := by rw [show R=1 by omega]
    have hr₂ := (lift_iff hb).mpr hr₁
    rw [mul_one] at hr₂
    exact h.reduced hx hy hr₂
  apply (lift_iff hb).mp
  apply (numerator_lift hx hy).mpr
  have h₁ := mult_eq (x/d) d
  rw [Nat.div_mul_cancel h.divides] at h₁
  rw [h₁,mul_left_comm]
  refine Nat.mul_dvd_mul_left _ ?_
  exact (dvd_of_eq (Nat.mul_div_cancel' (all_mod_dvd d)).symm).trans
    (Nat.mul_dvd_mul_right h.earlier _)

theorem Threshold.primitive_tail (h : Threshold x y P) (hp : 1<P)
    {r k : ℕ} (hr : r.Prime) (hb : numerator x y P = r^k) :
    ∃ d, 2≤d ∧ d<x ∧ d∣x ∧ r∣a d/M d ∧
      ¬r^k∣mult (x/d) d ∧ ¬a d∣P*mult d y ∧ ¬a d∣P*mult d (x/d*y) := by
  obtain ⟨d,hd⟩ := h.locate hp
  obtain ⟨s,hs,hs₁,hs₂,_⟩ := hd.witness h.left h.right
  rw [hb] at hs₂
  have he := (Nat.prime_dvd_prime_iff_eq hs hr).mp (hs.dvd_of_dvd_pow hs₂)
  subst s
  exact ⟨d,hd.lower,hd.proper,hd.divides,hs₁,by rw [←hb];exact hd.reduced h.left h.right,
    hd.mult_loss h.right⟩

theorem FirstBelow.at_factor (h : FirstBelow x y P)
    (hd : FinalLoss d x y P) :
    a d < P*mult d (x/d*y) ∧ a d < P*mult d y := by
  have hd₀ := hd.lower
  have hd₁ := hd.proper
  have h₀ := Nat.pos_of_dvd_of_pos hd.divides h.left
  have h₁ := Nat.div_pos hd₁.le h₀
  have h₂ : d*(x/d*y)=x*y := by rw [←mul_assoc,Nat.mul_div_cancel' hd.divides]
  have h₃ : a d ≤ P*mult d (x/d*y) := by
    by_contra! hh
    exact h.leftmost h₂ hd₁ ⟨h₀,Nat.mul_pos h₁ h.right,
      by rw [mult_eq d,←mul_assoc];exact Nat.mul_lt_mul_of_pos_right hh (pos _ (Nat.mul_pos h₁ h.right))⟩
  have h₄ := h.threshold.before h₀ hd₁
  obtain ⟨h₅,h₆⟩ := hd.mult_loss h.right
  have h₇ : a d < P*mult d y := lt_of_le_of_ne h₄ (fun he => h₅ (dvd_of_eq he))
  exact ⟨lt_of_le_of_ne h₃ (fun he => h₆ (dvd_of_eq he)),h₇⟩

theorem Threshold.prime_losses (h : Threshold x y P) (hp : 1<P)
    (hr : (numerator x y P).Prime) :
    let r := numerator x y P
    ∃ d e, 2≤d ∧ 2≤e ∧ d<x ∧ e<y ∧ d∣x ∧ e∣y ∧
      r∣(a d/M d).gcd (a e/M e) ∧
      ¬r∣mult (x/d) d*mult (y/e) e ∧
      ¬a d∣P*mult d y ∧ ¬a e∣P*mult e x := by
  intro r
  have h₁ : numerator y x P=r^1 := by rw [pow_one,numerator_swap]
  obtain ⟨d,hd,hd',hi,hd₁,hd₂,hd₃,_⟩ := h.primitive_tail hp hr (pow_one r).symm
  obtain ⟨e,he,he',hj,he₁,he₂,he₃,_⟩ := h.symm.primitive_tail hp hr h₁
  rw [pow_one] at hd₂ he₂
  exact ⟨d,e,hd,he,hd',he',hi,hj,Nat.dvd_gcd hd₁ he₁,
    fun h' => (hr.dvd_mul.mp h').elim hd₂ he₂,hd₃,he₃⟩

theorem Threshold.missing_bound (h : Threshold x y P) (hp : 1<P) :
    let B := numerator x y P
    let T := a x / B
    let U := a y / B
    T + P ≤ incrementAt x ∧ U + P ≤ incrementAt y ∧
      (∃ c, c<B ∧ P*a (x*y)=c*(T*a y) ∧ c.Coprime B) := by
  intro B T U
  have ht {i j : ℕ} (hh : Threshold i j P) :
      a i/numerator i j P+P≤ incrementAt i := by
    have h₀ := (hh.deficit hp.le).2
    have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hh.mult_bound)
      (Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
    have h₂ := missing_pos (P*mult i j) (pos _ hh.left)
    have h₃ : a i/numerator i j P=(a i).gcd (P*mult i j) := by
      rw [numerator_eq hh.left hh.right]
      apply Nat.eq_of_mul_eq_mul_left h₂
      have hd : missing (a i) (P*mult i j)∣a i :=
        Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
      rw [Nat.mul_div_cancel' hd,missing,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
    exact (Nat.add_le_add_right (h₃.le.trans h₁) _).trans h₀
  refine ⟨ht h,by unfold U B;rw [numerator_swap];exact ht h.symm,?_⟩
  let c := missing (P*mult x y) (a x)
  have hg := Nat.gcd_pos_of_pos_right (P*mult x y) (pos _ h.left)
  have h₀ : B=missing (a x) (P*mult x y) := numerator_eq h.left h.right
  have h₁ : B*(P*mult x y).gcd (a x)=a x := by
    rw [h₀,Nat.gcd_comm,missing,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
  have h₂ : T=(P*mult x y).gcd (a x) := by
    unfold T
    apply Nat.eq_of_mul_eq_mul_left (show 0<B from by rw [h₀];exact missing_pos _ (pos _ h.left))
    rw [Nat.mul_div_cancel' (show B∣a x from
      (numerator_common h.left h.right).trans (Nat.gcd_dvd_left ..)),h₁]
  have h₃ : c*(P*mult x y).gcd (a x)=P*mult x y :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  refine ⟨c,Nat.lt_of_mul_lt_mul_right (h₃.trans_lt (h.mult_bound.trans_eq h₁.symm)),?_,?_⟩
  · rw [mult_eq x y,←mul_assoc,←mul_assoc,h₂,h₃]
  unfold c
  rw [h₀,missing,missing,Nat.gcd_comm (a x)]
  exact Nat.coprime_div_gcd_div_gcd hg

theorem numerator_reduce (hx : 0<x) (hy : 0<y) :
    numerator x y P∣missing ((a x).gcd (a y)) P := by
  let C := (a x).gcd (a y)
  have h₀ : 0<C := Nat.gcd_pos_of_pos_left _ (pos _ hx)
  have h₁ : C∣P*missing C P := (lift_iff h₀).mpr dvd_rfl
  have h₂ : (a x).lcm (a y)∣a (x*y) :=
    Nat.lcm_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..))
  have h₃ := Nat.mul_dvd_mul h₁ h₂
  change (a x).gcd (a y)*(a x).lcm (a y)∣_ at h₃
  rw [Nat.gcd_mul_lcm,mul_right_comm P] at h₃
  exact (lift_iff (Nat.mul_pos (pos _ hx) (pos _ hy))).mp h₃

theorem Threshold.power_overlap (h : Threshold x y P) (hp : 1<P)
    {r k : ℕ} (hr : r.Prime) (hb : missing ((a x).gcd (a y)) P ∣ r^k) :
    ∃ d e, 2≤d ∧ 2≤e ∧ d<x ∧ e<y ∧ d∣x ∧ e∣y ∧
      r∣(a d/M d).gcd (a e/M e) ∧
      ¬r^k∣mult (x/d) d ∧ ¬r^k∣mult (y/e) e ∧
      ¬a d∣P*mult d y ∧ ¬a e∣P*mult e x := by
  obtain ⟨j,hj,hj'⟩ := (Nat.dvd_prime_pow hr).mp
    ((numerator_reduce h.left h.right).trans hb)
  obtain ⟨d,hd,hd',hi,hd₁,hd₂,hd₃,_⟩ := h.primitive_tail hp hr hj'
  obtain ⟨e,he,he',hf,he₁,he₂,he₃,_⟩ := h.symm.primitive_tail hp hr
    ((numerator_swap y x P).trans hj')
  exact ⟨d,e,hd,he,hd',he',hi,hf,Nat.dvd_gcd hd₁ he₁,
    fun hh => hd₂ ((pow_dvd_pow r hj).trans hh),
    fun hh => he₂ ((pow_dvd_pow r hj).trans hh),hd₃,he₃⟩

def RatioCandidate (x y P B : ℕ) : Prop :=
  max (a x / M x) (a y / M y) < B ∧
  B ∣ missing ((a x).gcd (a y)) P ∧
  a x / B + P ≤ incrementAt x ∧ a y / B + P ≤ incrementAt y ∧
  (∃ d, 2≤d ∧ d<x ∧ d∣x ∧ 1< missing B (mult (x/d) d) ∧
    missing B (mult (x/d) d)∣a d / M d) ∧
  (∃ e, 2≤e ∧ e<y ∧ e∣y ∧ 1< missing B (mult (y/e) e) ∧
    missing B (mult (y/e) e)∣a e / M e)

theorem Threshold.ratio_candidate (h : Threshold x y P) (hp : 1<P) :
    RatioCandidate x y P (numerator x y P) := by
  have h₀ := h.symm.numerator_size hp
  rw [numerator_swap] at h₀
  have h₁ := h.missing_bound hp
  obtain ⟨d,hd⟩ := h.locate hp
  obtain ⟨e,he⟩ := h.symm.locate hp
  refine ⟨max_lt (h.numerator_size hp) h₀,numerator_reduce h.left h.right,
    h₁.1, h₁.2.1, ⟨d,hd.lower,hd.proper,hd.divides,hd.ratio_factor h.left h.right⟩,
    e,he.lower,he.proper,he.divides,?_⟩
  rw [numerator_swap]
  exact he.ratio_factor h.right h.left

theorem product_of_no_ratio (hx : 0<x) (hy : 0<y)
    (hcand : ∀ i j B, 3≤ i → i≤x → ¬i.Prime → 3≤j → j≤y → ¬j.Prime →
      ¬RatioCandidate i j 2 B) :
    a x*a y ≤ 2*a (x*y) := by
  by_contra! hs
  obtain ⟨i,j,hi,hj,ht⟩ := (show Below x y 2 from ⟨hx,hy,hs⟩).reduce
  obtain ⟨hi₀,hni⟩ := (ht.dropAt (by decide)).composite
  obtain ⟨hj₀,hnj⟩ := (ht.symm.dropAt (by decide)).composite
  exact hcand i j _ hi₀ hi hni hj₀ hj hnj (ht.ratio_candidate (by decide))

theorem ratio_descent (hu : Bad H) (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime)
    {t z b K : ℕ} (ht : t<x) (hz : z<y) (hxy : x*y≤H)
    (ha : a H=(a x).lcm (a y)*K)
    (hb : b∣a (H-1)) (h₁ : b∣a t) (h₂ : b∣a z)
    (hs : (a x-a t)*(a y-a z)*K<(a x).gcd (a y)+b)
    (hcand : ∀ i j B, 3≤ i → i<x → ¬i.Prime → 3≤j → j<y → ¬j.Prime →
      ¬RatioCandidate i j (incrementAt x*incrementAt y) B) :
    Bad y ∧ Earlier H := by
  rcases corner_drop hu hx hy hc ht hz hxy ha hb h₁ h₂ hs with
    h|⟨hp,i,j,hi,hj,ht,ha,hb⟩
  · exact h
  exact (hcand i j _ ha.composite.1 hi ha.composite.2 hb.composite.1 hj
    hb.composite.2 (ht.ratio_candidate hp)).elim

theorem product_of_power_overlap (hx : 0<x) (hy : 0<y) (hp : 1<P)
    (h : ∀ i j : ℕ, 3≤ i → 3≤j → i≤x → j≤y → ¬i.Prime → ¬j.Prime →
      a i*a j ≤ P*a (i*j) ∨
      missing ((a i).gcd (a j)) P ≤ max (a i/M i) (a j/M j) ∨
      ∃ r k : ℕ, r.Prime ∧ missing ((a i).gcd (a j)) P ∣ r^k ∧
        ∀ d e, 2≤d → 2≤e → d< i → e<j → d∣ i → e∣j →
          ¬r∣(a d/M d).gcd (a e/M e)) :
    a x*a y ≤ P*a (x*y) := by
  by_contra! hs
  obtain ⟨i,j,hi,hj,ht⟩ := (show Below x y P from ⟨hx,hy,hs⟩).reduce
  obtain ⟨hi₀,hni⟩ := (ht.dropAt hp).composite
  obtain ⟨hj₀,hnj⟩ := (ht.symm.dropAt hp).composite
  rcases h i j hi₀ hj₀ hi hj hni hnj with h₀|h₀|⟨r,k,hr,hb,hh⟩
  · exact ht.small.not_ge h₀
  · have h₁ := Nat.le_of_dvd
      (missing_pos P (Nat.gcd_pos_of_pos_left _ (pos _ ht.left)))
      (numerator_reduce (P:=P) ht.left ht.right)
    have h₂ := ht.numerator_size hp
    have h₃ := ht.symm.numerator_size hp
    rw [numerator_swap] at h₃
    omega
  obtain ⟨d,e,hd,he,hd',he',hdi,hej,hg,_⟩ := ht.power_overlap hp hr hb
  exact hh d e hd he hd' he' hdi hej hg

end A211384Global
#print axioms A211384Global.FinalLoss.ratio_factor
#print axioms A211384Global.Threshold.numerator_size
#print axioms A211384Global.Threshold.missing_bound
#print axioms A211384Global.Threshold.prime_losses
#print axioms A211384Global.FirstBelow.at_factor
#print axioms A211384Global.Threshold.power_overlap
#print axioms A211384Global.product_of_power_overlap
#print axioms A211384Global.Threshold.ratio_candidate
#print axioms A211384Global.ratio_descent
#print axioms A211384Global.product_of_no_ratio
