import A211384Track22FinitePowerEdges

/-!
# The exponent bound on any exact divisor

Use the common prime base instead of alignment to obtain the
left endpoint. The count still uses the absence of earlier
exceptions. It does not require that n itself has a unit step.
-/

namespace A211384Rounding.PowerLoss.Flat
open ExactFactors

variable {n p q t r s e f g b k v x y u : ℕ} {L : List ℕ}

theorem product_tail (h : Flat n) (hp : p.Prime) (hq : q.Prime)
    (hl : p < q) (hd : p*q*y ∣ n) :
    a (p*q*y) = a (q*y*(p-1)) + a (q*y) ∧
    a (p*q*y) = a (p*y*(q-1)) + a (p*y) := by
  have hu : p*(q*y) ∣ n := by rwa [← Nat.mul_assoc]
  have hv : q*(p*y) ∣ n := by rwa [Nat.mul_left_comm]
  have hp₃ := h.large hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hu)
  constructor
  · rw [Nat.mul_assoc,h.mul _ _ hu,Nat.mul_comm (q*y),h.edge hp hu,
      prime_step (prime_iff.mpr hp) hp₃,Nat.add_mul,Nat.one_mul]
  rw [Nat.mul_assoc,Nat.mul_left_comm p q,h.mul _ _ hv,Nat.mul_comm (p*y),h.edge hq hv,
    prime_step (prime_iff.mpr hq) (by omega),Nat.add_mul,Nat.one_mul]

theorem lift_location (h : Flat n) (hp : p.Prime) (hq : q.Prime)
    (hl : p < q) (hd : p*q*y ∣ n) (hr : 1 < r) (he : a p = r^e)
    (hf : a q = r^f) (hn : ¬e ∣ f) :
    a (p*q*y) = a (p*q*y - q%(p-1)*y) + r^(f%e)*a y := by
  have hdd := Nat.dvd_trans (Nat.dvd_mul_right ..) hd
  have hp' := Nat.dvd_trans (Nat.dvd_mul_right ..) hdd
  have hp₃ := h.large hp hp'
  have hy := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd h.pos)
  have hu := positive hy
  have hl' := Nat.le_mul_of_pos_right p hq.pos
  have ht := Nat.le_mul_of_pos_left q hp.pos
  have hw := positive (show 0 < p-1 by omega)
  have ha := prime_step (prime_iff.mpr hp) hp₃
  have hz := h.product_tail hp hq hl hd
  have hz' : a (p*q*y) = a (p*q)*a y := h.mul _ _ hd
  have hx : a (p*y) = a p*a y := h.mul _ _ (Nat.dvd_trans
    (Nat.mul_dvd_mul (Nat.dvd_mul_right ..) (dvd_refl _)) hd)
  obtain ⟨h₁,h₂,h₃⟩ := pair_remainder hp hp₃ hq hl
  have he' : 0 < e := by
    by_contra! h₀
    rw [show e = 0 by omega,pow_zero] at he
    omega
  obtain ⟨hv,hv',hv''⟩ := power_remainder (z:=p*q) hr he' hn
    (by rw [h.mul _ _ hdd,he,hf])
  rw [show r^e-1 = a (p-1) by omega] at hv' hv''
  have hj : a (p-1)*a y ∣ a (p*q*y - q%(p-1)*y) := by
    rw [← Nat.sub_mul,← h.edge hp (Nat.dvd_trans
      (Nat.mul_dvd_mul (Nat.dvd_mul_right ..) (dvd_refl _)) hd)]
    exact divides (Nat.mul_dvd_mul h₃ (dvd_refl _))
  have h₀ := strict_index (Nat.mul_lt_mul_of_pos_right
    (show p*(q-1) < p*q-q%(p-1) by rw [Nat.mul_sub,Nat.mul_one];omega) hy)
  rw [Nat.mul_right_comm p (q-1),Nat.sub_mul] at h₀
  have h₀' := strict_index (Nat.mul_lt_mul_of_pos_right
    (show p*q-q%(p-1) < p*q by omega) hy)
  rw [Nat.sub_mul] at h₀'
  have h₄ := hz.2
  have hv₀ := Nat.mul_pos hv hu
  have hv₁ := Nat.mul_lt_mul_of_pos_right hv' hu
  have h₆ : a y ∣ a (p*y*(q-1)) := divides
    (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..))
  have h₇ : a y ∣ a (p*q*y-q%(p-1)*y) := Nat.dvd_trans (Nat.dvd_mul_left ..) hj
  have h₈ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₀) (Nat.dvd_sub h₇ h₆)
  rw [hx,ha,Nat.add_mul,Nat.one_mul] at h₄
  have h₉ := Nat.mul_dvd_mul hv'' (dvd_refl (a y))
  rw [Nat.sub_mul,← hz'] at h₉
  let J := a (p*q*y-q%(p-1)*y)
  have h₁₀ : a (p-1)*a y ∣ J - (a (p*q*y) - r^(f%e)*a y) := Nat.dvd_sub hj h₉
  have h₁₁ : a (p-1)*a y ∣ a (p*q*y) - r^(f%e)*a y - J := Nat.dvd_sub h₉ hj
  change a (p*q*y) = J + r^(f%e)*a y
  change _ < J at h₀
  change J < _ at h₀'
  change a y ≤ J - _ at h₈
  rcases lt_trichotomy J (a (p*q*y)-r^(f%e)*a y) with ht'|ht'|ht'
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt ht') h₁₁
    omega
  · omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt ht') h₁₀
  omega

theorem location (h : Flat n) (hp : p.Prime) (hq : q.Prime)
    (hl : p < q) (hd : n = p*q*y) (hr : 1 < r) (hs : a n = r^s)
    (he : a p = r^e) (hf : a q = r^f) (hn : ¬e ∣ f) :
    Mark n r s (q%(p-1)*y) (e*(f/e+1)) := by
  have hm := h.lift_location hp hq hl (dvd_of_eq hd.symm) hr he hf hn
  have hi := Nat.dvd_trans (Nat.dvd_mul_right ..) (dvd_of_eq hd.symm)
  have hb := h.large hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hi)
  have hy := Nat.pos_of_mul_pos_left (hd ▸ h.pos : 0 < p*q*y)
  have ha : r^s = r^(e+f) * a y := by
    rw [← hs,hd,h.mul _ _ (dvd_of_eq hd.symm),h.mul _ _ hi,he,hf,pow_add]
  have ht : e+f = e*(f/e+1)+f%e := by
    have := Nat.mod_add_div f e
    rw [Nat.mul_add,Nat.mul_one]
    omega
  rw [ht,pow_add,Nat.mul_assoc] at ha
  have hw := (Nat.pow_dvd_pow_iff_le_right hr).mp
    (show r^(e*(f/e+1)) ∣ r^s from ⟨_,ha⟩)
  have hu : r^(s-e*(f/e+1)) = r^(f%e)*a y := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (show 0 < r by omega) (n:=e*(f/e+1)))
    rw [← pow_add,Nat.add_sub_of_le hw]
    exact ha
  have hl' := (pair_remainder hp hb hq hl).2.1
  have hl'' := Nat.le_mul_of_pos_right p hq.pos
  exact ⟨by rw [hd];exact Nat.mul_lt_mul_of_pos_right (by omega) hy,hw,by rw [hd,hu];exact hm⟩

theorem pair_descent (h : Flat n) (hp : p.Prime) (hq : q.Prime)
    (hl : p ≤ q) (hd : p*q ∣ n) (ha : a (p-1) ∣ a (q-1)) :
    a (p*q) = a (p*q-1) + 1 := by
  have hp₃ := h.large hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hd)
  have hap := prime_step (prime_iff.mpr hp) hp₃
  have hq₃ := h.large hq (Nat.dvd_trans (Nat.dvd_mul_left ..) hd)
  have he := h.mul _ _ hd
  rcases hl.eq_or_lt with h'|h'
  · subst q
    rw [← sq]
    exact sq_jump (g:=1) (R:=a p) hp.one_lt (by decide) (lt_trans hp.one_lt (above hp.one_lt))
      (by rw [Nat.one_mul]) (by rw [Nat.one_mul,hap,Nat.add_sub_cancel])
      (by rw [Nat.one_mul,sq,sq,he])
  obtain ⟨hv,hv',hv''⟩ := pair_remainder hp hp₃ hq h'
  have hb := Nat.le_mul_of_pos_right p hq.pos
  have hi := strict_index (show (q-1)*p < p*q-q%(p-1) by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm q]
    omega)
  rw [h.edge hq (by rwa [Nat.mul_comm] : q*p ∣ n)] at hi
  have hk := Nat.le_of_dvd (Nat.sub_pos_of_lt hi) (Nat.dvd_sub (divides hv'')
    (Nat.dvd_trans ha (Nat.dvd_mul_right ..)))
  have hh := term_mono (show p*q-q%(p-1) ≤ p*q-1 by omega)
  have hh' := strict_index (show p*q-1 < p*q by omega)
  rw [prime_step (prime_iff.mpr hq) hq₃,Nat.mul_add,Nat.mul_one,Nat.mul_comm (a p)] at he
  omega

theorem pair_incomparable (h : Flat n) (hn : ¬Earlier n)
    (hp : p.Prime) (hq : q.Prime) (hl : p ≤ q) (hd : p*q ∣ n) (ht : p*q < n)
    (he : a p = r^e) (hf : a q = r^f) : ¬e ∣ f := by
  intro hdiv
  have hp₃ := h.large hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hd)
  have hq₃ := h.large hq (Nat.dvd_trans (Nat.dvd_mul_left ..) hd)
  have ha := Nat.pow_sub_one_dvd_pow_sub_one r hdiv
  rw [← he,← hf,prime_step (prime_iff.mpr hp) hp₃,prime_step (prime_iff.mpr hq) hq₃,
    Nat.add_sub_cancel,Nat.add_sub_cancel] at ha
  have hj := h.pair_descent hp hq hl hd ha
  have h₁ := Nat.le_mul_of_pos_right p hq.pos
  have h₁₀ : p*q ≠ 10 := by
    intro h'
    exact h.odd (Nat.dvd_trans (by rw [h'];decide : 2 ∣ p*q) hd)
  have h₂₅ : p*q ≠ 25 := by
    intro h'
    have hd₅ : p ∣ 5 := hp.dvd_of_dvd_pow (n:=2)
      (by rw [show 5^2 = 25 by decide,← h'];exact Nat.dvd_mul_right ..)
    have hp₅ := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hd₅
    have hq₅ : q = 5 := by rw [hp₅] at h';omega
    rw [hp₅,hq₅] at hd
    exact (by decide +kernel : a (5*5) ≠ a 5*a 5) (h.mul _ _ hd)
  apply hn
  refine ⟨p*q,ht,by omega,Nat.not_prime_mul hp.ne_one hq.ne_one,h₁₀,h₂₅,?_⟩
  simpa only [a_eq] using hj

theorem distinct_quotients (h : Flat n) (hn : ¬Earlier n)
    (hp : p.Prime) (hq : q.Prime) (ht : t.Prime) (hl : p < q) (hl' : q < t)
    (hd : p*q*t ∣ n) (hr : 1 < r) (hs : a n = r^s)
    (he : a p = r^e) (hf : a q = r^f) (hg : a t = r^g) :
    f/e ≠ g/e := by
  obtain ⟨y,hy⟩ := hd
  have hy₀ := Nat.pos_of_mul_pos_left (hy ▸ h.pos : 0 < p*q*t*y)
  have hq₁ : 1 < q*y := lt_of_lt_of_le hq.one_lt (Nat.le_mul_of_pos_right _ hy₀)
  have ht₁ : 1 < t*y := lt_of_lt_of_le ht.one_lt (Nat.le_mul_of_pos_right _ hy₀)
  have hi : n = p*q*(t*y) := by rw [← Nat.mul_assoc,← hy]
  have hi' : n = p*t*(q*y) := by rw [← Nat.mul_assoc,Nat.mul_right_comm p t,← hy]
  have hd₁ : p*q ∣ n := ⟨_,hi⟩
  have hd₂ : p*t ∣ n := ⟨_,hi'⟩
  have hl₁ : p*q < n := by
    rw [hi,Nat.mul_comm (p*q)]
    exact lt_index ht₁ (Nat.mul_pos hp.pos hq.pos)
  have hl₂ : p*t < n := by
    rw [hi',Nat.mul_comm (p*t)]
    exact lt_index hq₁ (Nat.mul_pos hp.pos ht.pos)
  have hu := h.location hp hq hl hi hr hs he hf
    (h.pair_incomparable hn hp hq hl.le hd₁ hl₁ he hf)
  have hv := h.location hp ht (hl.trans hl') hi' hr hs he hg
    (h.pair_incomparable hn hp ht (hl.trans hl').le hd₂ hl₂ he hg)
  intro h'
  exact distinct_offsets hp (h.large hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hd₁))
    hq ht hl hl' hy₀ ((Mark.unique hr hu hv).mpr (by rw [h']))

theorem triple (h : Flat n) (hn : ¬Earlier n)
    (hp : p.Prime) (hq : q.Prime) (ht : t.Prime) (hl : p ≤ q) (hl' : q ≤ t)
    (hd : p*q*t ∣ n) (hr : 1 < r) (hs : a n = r^s)
    (he : a p = r^e) (hf : a q = r^f) (hg : a t = r^g) :
    2*e ≤ g := by
  have hn' := Nat.le_of_dvd h.pos hd
  have hl₁ : p*q < n := lt_of_lt_of_le
    (by rw [Nat.mul_comm (p*q)];exact lt_index ht.one_lt (Nat.mul_pos hp.pos hq.pos)) hn'
  have hl₂ : q*t < n := lt_of_lt_of_le
    (by rw [Nat.mul_assoc];exact lt_index hp.one_lt (Nat.mul_pos hq.pos ht.pos)) hn'
  have h₁ := h.pair_incomparable hn hp hq hl (Nat.dvd_trans
    (Nat.dvd_mul_right ..) hd) hl₁ he hf
  have h₂ := h.pair_incomparable hn hq ht hl' (Nat.dvd_trans
    (Nat.dvd_mul_left ..) (by rwa [Nat.mul_assoc] at hd : p*(q*t) ∣ n)) hl₂ hf hg
  have hlt : p < q := hl.lt_of_ne (fun ha => by subst q;exact h₁ (dvd_of_eq
    ((Nat.pow_right_inj hr).mp (he.symm.trans hf))))
  have hlt' : q < t := hl'.lt_of_ne (fun ha => by subst t;exact h₂ (dvd_of_eq
    ((Nat.pow_right_inj hr).mp (hf.symm.trans hg))))
  have h₃ := h.distinct_quotients hn hp hq ht hlt hlt' hd hr hs he hf hg
  have h₄ := strict_index hlt
  have h₅ := strict_index hlt'
  rw [he,hf] at h₄
  rw [hf,hg] at h₅
  have hef := (Nat.pow_lt_pow_iff_right hr).mp h₄
  have hfg := (Nat.pow_lt_pow_iff_right hr).mp h₅
  by_contra! hu
  exact h₃ ((Nat.div_eq_of_lt_le (by omega : 1*e ≤ f) (by omega)).trans
    (Nat.div_eq_of_lt_le (by omega : 1*e ≤ g) (by omega)).symm)

theorem weight_sum (h : Flat n) (hr : r.Prime) (hs : a n = r^s)
    (hd : L.prod ∣ n) : a L.prod = r^(L.map (ExactFactors.weight r)).sum := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.prod_cons] at hd ⊢
    rw [h.mul p _ hd,weight_eq hr hs (Nat.dvd_trans (Nat.dvd_mul_right ..) hd),
      ih (Nat.dvd_trans (Nat.dvd_mul_left ..) hd),List.map_cons,List.sum_cons,pow_add]

theorem weight_bound (h : Flat n) (hn : ¬Earlier n)
    (hr : r.Prime) (hs : a n = r^s) (hl : Desc L) (hd : L.prod ∣ n)
    (hb : ∀ p ∈ L, ExactFactors.weight r p ≤ e) (he : 0 < e) :
    (L.map (ExactFactors.weight r)).sum < 4*e := by
  induction L using List.twoStepInduction generalizing e with
  | nil => simp;omega
  | singleton p =>
    have hh := hb p List.mem_cons_self
    simp only [List.map_singleton,List.sum_singleton]
    omega
  | cons_cons t q L ih _ =>
    have h₁ := hb t List.mem_cons_self
    have h₂ := hb q (by simp)
    simp only [List.map_cons,List.sum_cons]
    cases L with
    | nil => simp;omega
    | cons p l =>
      have hv : p*q*t ∣ n := by
        apply Nat.dvd_trans _ hd
        simp only [List.prod_cons]
        rw [Nat.mul_comm (p*q),Nat.mul_comm p q,← Nat.mul_assoc q p,← Nat.mul_assoc t (q*p)]
        exact Nat.dvd_mul_right ..
      have dp := Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)) hv
      have dq := Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)) hv
      have dt := Nat.dvd_trans (Nat.dvd_mul_left ..) hv
      have h₃ := h.triple hn hl.tail.tail.head hl.tail.head hl.head hl.tail.next hl.next hv
        hr.one_lt hs (weight_eq hr hs dp) (weight_eq hr hs dq) (weight_eq hr hs dt)
      have hv' : (p::l).prod ∣ n := by
        rw [List.prod_cons,List.prod_cons] at hd
        exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)) hd
      have h₄ := ih hl.tail.tail hv' (e:=ExactFactors.weight r p) (by
        intro x hx
        have hx' : x ≤ p := by
          rcases List.mem_cons.mp hx with he'|hs'
          · exact he'.le
          exact (List.pairwise_cons.mp hl.tail.tail.2).1 x hs'
        have hd' := Nat.dvd_trans (List.dvd_prod hx) hv'
        have hlt := term_mono hx'
        rw [weight_eq hr hs hd',weight_eq hr hs dp] at hlt
        exact (Nat.pow_le_pow_iff_right hr.one_lt).mp hlt)
        (weight_pos hr hs hl.tail.tail.head dp)
      omega

theorem leading (h : Flat n) (hn : ¬Earlier n) (hr : r.Prime) (hs : a n = r^s)
    (hl : Desc (t::L)) (hd : (t::L).prod = n) : s < 4*ExactFactors.weight r t := by
  have hv := dvd_of_eq hd
  have ht := Nat.dvd_trans (List.dvd_prod (List.mem_cons_self (a:=t) (l:=L))) hv
  have ha := h.weight_sum hr hs hv
  rw [hd,hs] at ha
  rw [(Nat.pow_right_inj hr.one_lt).mp ha]
  refine h.weight_bound hn hr hs hl hv ?_ (weight_pos hr hs hl.head ht)
  intro x hx
  have hx' := Nat.dvd_trans (List.dvd_prod hx) hv
  have hxt : x ≤ t := by
    rcases List.mem_cons.mp hx with he'|he'
    · exact he'.le
    exact (List.pairwise_cons.mp hl.2).1 x he'
  have hc := term_mono hxt
  rw [weight_eq hr hs hx',weight_eq hr hs ht] at hc
  exact (Nat.pow_le_pow_iff_right hr.one_lt).mp hc

end A211384Rounding.PowerLoss.Flat

#print axioms A211384Rounding.PowerLoss.Flat.triple
#print axioms A211384Rounding.PowerLoss.Flat.leading
