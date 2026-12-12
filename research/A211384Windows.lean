import A211384Super

/-!
# A local bound at the doubling threshold for A211384

For each cap C every reduced residue class has a subclass in which at most C−2
primes lie in any interval (l,n] with a(2n) ≤ C a(l). In particular the
earlier term at the (C−1)-th preceding prime of this class is small, even
when the primes are much closer than a fixed proportion of n.

We work in two cases. If bounded intervals have bounded length, a modulus
larger than that bound is enough. Otherwise two applications of the transfer
argument from SuperGrowth find large common divisors at coprime indices.
This gives a residue class forcing a rise of at least one in the integer
doubling multiplier at every prime with bounded multiplier.
-/

namespace A211384Windows

open Filter Finset SuperGrowth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

def interval (q r l n : ℕ) : Finset ℕ :=
  (Ioc l n).filter (fun p => p.Prime ∧ p ≡ r [MOD q])

private def long (C : ℕ) :=
  ∀ D : ℕ, ∃ l n : ℕ, 0 < l ∧ l+D ≤ n ∧ a (2*n) ≤ C * a l

private theorem cap {C l n x : ℕ} (h : a (2*n) ≤ C * a l)
    (hl : l ≤ x) (hu : x ≤ n) : Q 2 x ≤ C := by
  apply Nat.div_le_of_le_mul
  rw [mul_comm (a x) C]
  exact ((increasing.monotone (Nat.mul_le_mul_left _ hu)).trans h).trans
    (Nat.mul_le_mul_left _ (increasing.monotone hl))

private theorem transfer {C : ℕ} (hc : long C) (j : ℕ) (u : ℕ) (hu : 0 < u) :
    ∀ b : ℕ, Odd b → b.Coprime u → ∃ d t, Odd d ∧ d.Coprime u ∧
      0 < t ∧ t ≤ C^j ∧ a (2^j*b) ∣ t * a d := by
  induction j with
  | zero =>
    intro b hb hb'
    exact ⟨b,1,hb,hb',by decide,by simp,by simp⟩
  | succ j ih =>
    intro b hb hbu
    have hb' : 0 < b := by obtain ⟨v,hv⟩ := hb; omega
    let m := 2^j*b
    have hm : 0 < m := by unfold m; positivity
    let B := 2*u*m
    have hB : 0 < B := by unfold B; positivity
    obtain ⟨l,n,hl',hn,hs⟩ := hc (B+m)
    let w := l/B+1
    let t := 2*(w*u)+1
    let x := m*t
    have hw : x = B*(l/B) + B + m := by unfold x t w B; ring
    have hl : l < x := by
      have hz := Nat.lt_mul_div_succ l hB
      rw [Nat.mul_add,mul_one] at hz
      omega
    have hx : x ≤ n := by
      have hz := Nat.mul_div_le l B
      omega
    have hQ' := cap hs hl.le hx
    have hQpos : 0 < Q 2 x := by
      have hh : 0 < a (2*x) := lt_of_lt_of_le (by omega : 0 < 2*x) (increasing.id_le _)
      rw [← mul_Q] at hh
      exact Nat.pos_of_mul_pos_right hh
    have htu : t.Coprime u := by
      have he : t ≡ 1 [MOD u] := by
        rw [show t = 1+(2*w)*u by unfold t; ring]
        exact Nat.add_mul_mod_self_right _ _ _
      rw [Nat.coprime_iff_gcd_eq_one,he.gcd_eq]
      simp
    obtain ⟨d,k,hd,hdu,hk,hk',hdiv⟩ := ih (b*t) (hb.mul ⟨w*u,rfl⟩) (hbu.mul_left htu)
    refine ⟨d, Q 2 x*k, hd, hdu, Nat.mul_pos hQpos hk,
      by rw [pow_succ']; exact Nat.mul_le_mul hQ' hk',?_⟩
    rw [← mul_assoc] at hdiv
    change a x ∣ k * a d at hdiv
    rw [mul_assoc]
    refine dvd_trans ?_ (mul_dvd_mul_left (Q 2 x) hdiv)
    rw [mul_Q]
    apply term_dvd
    rw [pow_succ',mul_assoc]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_right ..)

private theorem jump {C : ℕ} (hc : long C) (u v : ℕ) (hu : 0 < u) (hv : v.Coprime u) :
    ∃ q r : ℕ, q ≠ 0 ∧ r.Coprime q ∧ u ∣ q ∧ r ≡ v [MOD u] ∧
      ∀ p : ℕ, 2 < p → p.Prime → p ≡ r [MOD q] → Q 2 p ≤ C → Q 2 (p-1) < Q 2 p := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (superpolynomial (3*C))
  let j := N+1
  let m := 2^j
  have hm : 0 < m := by unfold m; positivity
  have hbig : C^j * C^j * C < a m := by
    have hj : 1 ≤ j := by unfold j; omega
    have hmn : N ≤ m := by
      have := Nat.lt_two_pow_self (n:=j)
      unfold m j at *
      omega
    apply lt_of_le_of_lt _ (hN m hmn)
    have hz : C ≤ 2^C := (Nat.lt_two_pow_self (n:=C)).le
    have hz' := Nat.pow_le_pow_left hz j
    have hb : C ≤ (2^C)^j := hz.trans (Nat.le_self_pow (by omega) _)
    calc
      _ ≤ (2^C)^j * (2^C)^j * (2^C)^j := Nat.mul_le_mul (Nat.mul_le_mul hz' hz') hb
      _ = m^(3*C) := by
        rw [← pow_add,← pow_add,← pow_mul,show 3*C = C+C+C by omega]
        unfold m
        rw [← pow_mul]
        congr 1
        ring
  obtain ⟨e,k,hoe,heu,hk,hk',hea⟩ := transfer hc j u hu 1 (by decide) (Nat.coprime_one_left _)
  have he : 0 < e := by obtain ⟨y,hy⟩ := hoe; omega
  obtain ⟨d,t,hod,hdu,ht,ht',hda⟩ :=
    transfer hc j (e*u) (by positivity) 1 (by decide) (Nat.coprime_one_left _)
  rw [mul_one] at hda hea
  have hd : 0 < d := by obtain ⟨y,hy⟩ := hod; omega
  have hcop : e.Coprime d := (hdu.of_dvd_right (dvd_mul_right ..)).symm
  obtain ⟨s,hs⟩ := hod
  have hi : 2*(s+1) ≡ 1 [MOD d] := by
    rw [show 2*(s+1) = 1+d by omega]
    exact Nat.add_mod_right _ _
  obtain ⟨r,hre,hrd⟩ := Nat.chineseRemainder hcop 1 (s+1)
  have hr : r.Coprime (e*d) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_iff_gcd_eq_one,hre.gcd_eq]
      simp
    · rw [Nat.coprime_iff_gcd_eq_one,hrd.gcd_eq]
      have h : (2*(s+1)).Coprime d := by rw [Nat.coprime_iff_gcd_eq_one,hi.gcd_eq]; simp
      exact h.of_dvd_left (dvd_mul_left ..)
  obtain ⟨R,hR,hRu⟩ := Nat.chineseRemainder (heu.mul_left
    (hdu.of_dvd_right (dvd_mul_left ..))) r v
  have hR' : R.Coprime (e*d*u) := by
    apply Nat.Coprime.mul_right
    · rwa [Nat.coprime_iff_gcd_eq_one,hR.gcd_eq,← Nat.coprime_iff_gcd_eq_one]
    · rwa [Nat.coprime_iff_gcd_eq_one,hRu.gcd_eq,← Nat.coprime_iff_gcd_eq_one]
  refine ⟨e*d*u,R,by positivity,hR',dvd_mul_left ..,hRu,?_⟩
  intro p hp hpr hRp hrq
  have hrp := (hRp.of_dvd (dvd_mul_right _ _)).trans hR
  have hx : e ∣ p-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp
    ((hrp.of_dvd (dvd_mul_right e d)).trans hre).symm
  have hy : d ∣ 2*p-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2*p)).mp
    ((((hrp.of_dvd (dvd_mul_left d e)).trans hrd).mul_left 2).trans hi).symm
  have h₁ : a m ∣ (k*t) * a (2*(p-1)) := by
    have hd' := hea.trans (mul_dvd_mul_left k (term_dvd (hx.trans (dvd_mul_left (p-1) 2))))
    rw [mul_comm k t,mul_assoc]
    exact dvd_mul_of_dvd_right hd' t
  have h₂ : a m ∣ (k*t) * a (2*p-1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (hda.trans (mul_dvd_mul_left t (term_dvd hy))) k
  have hl := increasing (show 2*(p-1) < 2*p-1 by omega)
  have hg := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos hk ht)))
    (Nat.dvd_sub h₂ h₁)
  have htop := increasing (show 2*p-1 < 2*p by omega)
  by_contra! hle
  have heq := mul_Q 2 (p-1)
  have hsum := mul_Q 2 p
  have hq := Nat.mul_le_mul_right (a (p-1)) hle
  rw [OMA.A211384.prime_increment p hp hpr,Nat.mul_add,Nat.mul_one] at hsum
  rw [← Nat.mul_sub] at hg
  have hsmall : a (2*p-1) - a (2*(p-1)) ≤ C := by omega
  exact hbig.not_ge (hg.trans (Nat.mul_le_mul (Nat.mul_le_mul hk' ht') hsmall))

private theorem lower {l : ℕ} (hl : 0 < l) : 2 * a l ≤ a (2*l) := by
  have h := increasing (show l < 2*l by omega)
  have hQ : 2 ≤ Q 2 l := by
    by_contra! he
    have hu := Nat.mul_le_mul_right (a l) (show Q 2 l ≤ 1 by omega)
    rw [mul_Q,one_mul] at hu
    omega
  simpa only [mul_Q] using Nat.mul_le_mul_right (a l) hQ

private theorem observed {C l n : ℕ} (hl : 2 ≤ l)
    (hc : a (2*n) ≤ C * a l) (p : ℕ) (hp : l < p) (hp' : p ≤ n)
    (hrise : Q 2 (p-1) < Q 2 p) :
    a (2*(p-1)) + a l ≤ a (2*p) ∧ a (2*p)/a l ≤ C := by
  have h₁ := Nat.mul_le_mul (show Q 2 (p-1) + 1 ≤ Q 2 p by omega)
    (increasing.monotone (show p-1 ≤ p by omega))
  rw [Nat.add_mul,one_mul,mul_Q,mul_Q] at h₁
  have h₂ := increasing.monotone (show l ≤ p-1 by omega)
  refine ⟨by omega,?_⟩
  apply Nat.div_le_of_le_mul
  rw [mul_comm (a l) C]
  exact (increasing.monotone (by omega : 2*p ≤ 2*n)).trans hc

/-- The modulus and class depend only on the cap, independently of both
endpoints of the interval. -/
theorem prime_subclass (C u v : ℕ) (hu : 0 < u) (hv : v.Coprime u) :
    ∃ q r : ℕ, q ≠ 0 ∧ r.Coprime q ∧ u ∣ q ∧ r ≡ v [MOD u] ∧ ∀ l n : ℕ, 2 ≤ l → l ≤ n →
      a (2*n) ≤ C * a l → #(interval q r l n) ≤ C-2 := by
  by_cases h : long C
  · obtain ⟨q,r,hq,hr,hd,he,hjump⟩ := jump h u v hu hv
    refine ⟨q,r,hq,hr,hd,he,?_⟩
    intro l n hl hn hc
    have ha := lt_of_lt_of_le (by omega : 0 < l) (increasing.id_le l)
    have obs (p : ℕ) (hp : p ∈ interval q r l n) :
        l < p ∧ a (2*(p-1)) + a l ≤ a (2*p) ∧ a (2*p)/a l ≤ C := by
      obtain ⟨ht,hpr,hres⟩ := mem_filter.mp hp
      obtain ⟨hlp,hpn⟩ := mem_Ioc.mp ht
      exact ⟨hlp,observed hl hc p hlp hpn
        (hjump p (by omega) hpr hres (cap hc hlp.le hpn))⟩
    let f (p : ℕ) := a (2*p)/a l
    have hlt (u v : ℕ) (hv : v ∈ interval q r l n) (huv : u < v) : f u < f v := by
      obtain ⟨_,hrise,_⟩ := obs v hv
      have hle := increasing.monotone (by omega : 2*u ≤ 2*(v-1))
      apply Nat.lt_of_succ_le
      apply (Nat.le_div_iff_mul_le ha).mpr
      unfold f
      rw [Nat.succ_mul]
      have := Nat.div_mul_le_self (a (2*u)) (a l)
      omega
    have maps : Set.MapsTo f (↑(interval q r l n)) ↑(Ioc 2 C) := by
      intro p hp
      obtain ⟨hlp,_,hu⟩ := obs p hp
      have h₂ : 2 ≤ f l := (Nat.le_div_iff_mul_le ha).mpr (lower (by omega))
      exact mem_Ioc.mpr ⟨h₂.trans_lt (hlt l p hp hlp),hu⟩
    have inj : Set.InjOn f ↑(interval q r l n) := by
      intro u hu v hv he
      rcases lt_trichotomy u v with h|h|h
      · exact (hlt _ _ hv h).ne he |>.elim
      · exact h
      · exact (hlt _ _ hu h).ne he.symm |>.elim
    simpa using card_le_card_of_injOn _ maps inj
  unfold long at h
  push Not at h
  obtain ⟨D,hD⟩ := h
  let r := v+u
  have hr : r ≡ v [MOD u] := Nat.add_mod_right v u
  have hr' : r.Coprime u := by
    rwa [Nat.coprime_iff_gcd_eq_one,hr.gcd_eq,← Nat.coprime_iff_gcd_eq_one]
  let q := (D+1)*r*u+u
  have hv' : r.Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    have hq : q ≡ u [MOD r] := by
      rw [show q = u+(D+1)*u*r by unfold q; ring]
      exact Nat.add_mul_mod_self_right _ _ _
    rw [hq.gcd_eq]
    exact hr'.symm.gcd_eq_one
  have hb : D < q := by
    have := Nat.le_mul_of_pos_right (D+1) (by unfold r; omega : 0 < r)
    have := Nat.le_mul_of_pos_right ((D+1)*r) hu
    unfold q
    omega
  have hd : u ∣ q := dvd_add (dvd_mul_left ..) dvd_rfl
  refine ⟨q,r,by omega,hv',hd,hr,?_⟩
  intro l n hl hn hc
  have hshort : n < l+D := by
    by_contra! hs
    exact hc.not_gt (hD l n (by omega) hs)
  by_cases hC : 3 ≤ C
  · have hu : #(interval q r l n) ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨ht,_,hm⟩ := mem_filter.mp hx
      obtain ⟨ht',_,hm'⟩ := mem_filter.mp hy
      obtain ⟨_,_⟩ := mem_Ioc.mp ht
      obtain ⟨_,_⟩ := mem_Ioc.mp ht'
      by_contra hxy
      rcases lt_or_gt_of_ne hxy with hlt|hlt
      · have := Nat.le_of_dvd (by omega : 0 < y-x)
          ((Nat.modEq_iff_dvd' hlt.le).mp (hm.trans hm'.symm))
        omega
      · have := Nat.le_of_dvd (by omega : 0 < x-y)
          ((Nat.modEq_iff_dvd' hlt.le).mp (hm'.trans hm.symm))
        omega
    omega
  have hne : n = l := by
    by_contra hne
    have := increasing (by omega : 2*l < 2*n)
    have := lower (by omega : 0 < l)
    have := Nat.mul_le_mul_right (a l) (show C ≤ 2 by omega)
    omega
  simp [interval,hne]

theorem prime_bound (C : ℕ) :
    ∃ q r : ℕ, q ≠ 0 ∧ r.Coprime q ∧ ∀ l n : ℕ, 2 ≤ l → l ≤ n →
      a (2*n) ≤ C * a l → #(interval q r l n) ≤ C-2 := by
  obtain ⟨q,r,hq,hr,_,_,h⟩ := prime_subclass C 1 1 (by decide) (by decide)
  exact ⟨q,r,hq,hr,h⟩

/-- A low ratio forces the base term to beat the previous terms by
any prescribed factor K once there are enough intervening primes in
the specified class. -/
theorem earlier (C K : ℕ) :
    ∃ q r : ℕ, q ≠ 0 ∧ r.Coprime q ∧ ∀ l n : ℕ, 2 ≤ l → l ≤ n →
      a (2*n) ≤ C * a n → C*K-2 < #(interval q r l n) → K * a l < a n := by
  obtain ⟨q,r,hq,hr,hbound⟩ := prime_bound (C*K)
  refine ⟨q,r,hq,hr,?_⟩
  intro l n hl hn hc hmany
  by_contra! h
  have hu := hc.trans (Nat.mul_le_mul_left C h)
  rw [← mul_assoc] at hu
  exact hmany.not_ge (hbound l n hl hn hu)

def sparse (C q r n : ℕ) : Finset ℕ :=
  (interval q r 0 n).filter (fun p => a (2*p) ≤ C * a p)

private theorem mem_sparse {C q r n p : ℕ} :
    p ∈ sparse C q r n ↔ p ≤ n ∧ p.Prime ∧ p ≡ r [MOD q] ∧ a (2*p) ≤ C * a p := by
  simp only [sparse,interval,mem_filter,mem_Ioc]
  grind [Nat.Prime.pos]

/-- Any two low indices within a factor of two jointly give a slow
interval with cap C². The endpoints need not be prime. -/
theorem dyadic (C u v : ℕ) (hu : 0 < u) (hv : v.Coprime u) :
    ∃ q r : ℕ, q ≠ 0 ∧ r.Coprime q ∧ u ∣ q ∧ r ≡ v [MOD u] ∧
      ∀ n : ℕ, #(sparse C q r (2*n)) ≤ #(sparse C q r n) + (C^2-2+1) := by
  obtain ⟨q,r,hq,hr,hd,he,hbound⟩ := prime_subclass (C^2) u v hu hv
  refine ⟨q,r,hq,hr,hd,he,?_⟩
  intro n
  let S := sparse C q r (2*n) \ sparse C q r n
  have hs : sparse C q r n ⊆ sparse C q r (2*n) := by
    intro p h
    rw [mem_sparse] at h ⊢
    exact ⟨by omega,h.2⟩
  suffices #S ≤ C^2-2+1 by
    unfold S at this
    rw [card_sdiff_of_subset hs] at this
    omega
  by_cases h : S.Nonempty
  · let x := S.min' h
    let y := S.max' h
    have mem {p} (hp : p ∈ S) :
        n < p ∧ p ≤ 2*n ∧ p.Prime ∧ p ≡ r [MOD q] ∧ a (2*p) ≤ C*a p := by
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
      rw [mem_sparse] at h1 h2
      exact ⟨lt_of_not_ge (fun h => h2 ⟨h,h1.2⟩),h1⟩
    obtain ⟨hxn,hx',hxp,_,hx⟩ := mem (min'_mem _ h)
    obtain ⟨_,hy',_,_,hy⟩ := mem (max'_mem _ h)
    have hxy : x ≤ y := min'_le _ _ (max'_mem _ h)
    have h₂ : a (2*y) ≤ C^2 * a x := by
      rw [sq,mul_assoc]
      exact hy.trans (Nat.mul_le_mul_left C
        ((increasing.monotone (by unfold x y; omega : y ≤ 2*x)).trans hx))
    have he' := hbound x y hxp.two_le hxy h₂
    have hsub : S ⊆ insert x (interval q r x y) := by
      intro p hp
      have hx' : x ≤ p := min'_le _ _ hp
      rcases hx'.eq_or_lt with heq|hlt
      · exact mem_insert.mpr (Or.inl heq.symm)
      obtain ⟨_,_,hp',hres,_⟩ := mem hp
      exact mem_insert.mpr (Or.inr
        (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt, le_max' _ _ hp⟩,hp',hres⟩))
    exact (card_le_card hsub).trans ((card_insert_le ..).trans (Nat.add_le_add_right he' 1))
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

/-- Among primes in a suitable reduced subclass, only logarithmically
many can have doubling multiplier at most C. -/
theorem logarithmic (C u v : ℕ) (hu : 0 < u) (hv : v.Coprime u) :
    ∃ q r : ℕ, q ≠ 0 ∧ r.Coprime q ∧ u ∣ q ∧ r ≡ v [MOD u] ∧
      ∀ k : ℕ, #(sparse C q r (2^k)) ≤ k * (C^2-2+1) := by
  obtain ⟨q,r,hq,hr,hd,he,h⟩ := dyadic C u v hu hv
  refine ⟨q,r,hq,hr,hd,he,?_⟩
  intro k
  induction k with
  | zero =>
    have hem : sparse C q r 1 = ∅ := by
      ext p
      rw [mem_sparse]
      simp only [notMem_empty,iff_false]
      rintro ⟨hp,hpr,_⟩
      have := hpr.two_le
      omega
    simp [hem]
  | succ k ih =>
    rw [pow_succ',Nat.succ_mul k]
    exact (h _).trans (Nat.add_le_add_right ih _)

end A211384Windows
