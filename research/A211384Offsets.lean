import A211384Multiples

/-!
# Offsets inside equality intervals at exceptional products

Suppose p < q are primes with a(p) = 2^t and a(q) = 2^u.
Equality a(pq) = a(p) a(q) forces a particular offset from pq to
give a prescribed power-of-two gap. Smaller offsets then give upper
bounds on terms at divisors of p−1 and q−1.
-/

namespace A211384Offsets
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research A211384Multiples
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

private theorem pred {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : a p = 2^t) :
    0 < t ∧ 2 ∣ a p ∧ p%12 = 11 ∧ a (p-1)=2^t-1 := by
  have ht : 0 < t := by
    by_contra! h0
    have : p ≤ a p := A211384Prefix.increasing.id_le _
    rw [show t=0 by omega,pow_zero] at he
    omega
  have he' : 2 ∣ a p := by rw [he]; exact dvd_pow_self _ ht.ne'
  refine ⟨ht,he',prime_with_even_term_mod_twelve hp hp5 he',?_⟩
  rw [← he,OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel]

private theorem rem_div {p q d : ℕ} (hp : 1 ≤ p) (hd : d ∣ p-1) :
    d ∣ p*q-q%d := by
  have h : p ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' hp).mpr hd).symm
  have h₁ : p*q ≡ q%d [MOD d] := by
    have := h.mul_right q
    rw [one_mul] at this
    rw [Nat.ModEq] at this ⊢
    rwa [Nat.mod_mod]
  exact h₁.symm.dvd'

private theorem pred_eq {p q k : ℕ}
    (hd : p-1 ∣ p*q-k) :
    a (p*q) ≡ a (p*q)-a (p*q-k) [MOD a (p-1)] := by
  have hm := A211384Prefix.increasing.monotone (Nat.sub_le (p*q) k)
  exact ((Nat.modEq_iff_dvd' (Nat.sub_le _ _)).mpr
    (by rw [Nat.sub_sub_self hm]; exact term_dvd hd)).symm

private theorem gap_small {p q k t u : ℕ} (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q)
    (hA : a p=2^t) (hB : a q=2^u) (he : a (p*q)=a p*a q)
    (hk : 0 < k) (hk' : k < p) :
    0 < a (p*q)-a (p*q-k) ∧ a (p*q)-a (p*q-k) < 2^t := by
  have hq' := (pred hq (by omega) hB).2.1
  have ha := tight hq (by omega) hq' hA (by omega) he.symm
  have hi : p*(q-1) < p*q-k := by
    have := Nat.le_mul_of_pos_right p hq.pos
    rw [Nat.mul_sub,mul_one]
    omega
  have hl := A211384Prefix.increasing hi
  have hu := A211384Prefix.increasing (show p*q-k < p*q from Nat.sub_lt
    (Nat.mul_pos (by omega) hq.pos) hk)
  have hm : a (p*q)=a (p*(q-1))+2^t := by
    rw [he,ha,← hA,OMA.A211384.prime_increment q (by omega) hq,mul_add,mul_one]
  omega

/-- The index offset q modulo (p−1) realizes the exponent offset u modulo t. -/
theorem exact_gap {p q t u : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hA : a p=2^t) (hB : a q=2^u) (he : a (p*q)=a p*a q) :
    a (p*q)-a (p*q-q%(p-1))=2^(u%t) := by
  obtain ⟨ht,_,hr,hpred⟩ := pred hp hp5 hA
  obtain ⟨_,_,hs,_⟩ := pred hq (by omega) hB
  have hk : 0 < q%(p-1) := by
    by_contra! hh
    have := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero (show q%(p-1)=0 by omega))
    omega
  have hk' := Nat.mod_lt q (show 0 < p-1 by omega)
  let D := a (p*q)-a (p*q-q%(p-1))
  have ⟨hD,hD'⟩ : 0 < D ∧ D < 2^t := gap_small hq hp5 hpq hA hB he hk (by omega)
  have hz : 2^(u%t) < (2:ℕ)^t := Nat.pow_lt_pow_right (by decide) (Nat.mod_lt u ht)
  have hz' : 0 < (2:ℕ)^(u%t) := by positivity
  have hd : a (p*q) ≡ D [MOD 2^t-1] := by
    rw [← hpred]
    exact pred_eq (rem_div (by omega) dvd_rfl)
  have hX : 2^t ≡ 1 [MOD 2^t-1] := ((Nat.modEq_iff_dvd'
    (Nat.one_le_pow _ _ (by decide : 0 < 2))).mpr dvd_rfl).symm
  have hxy : a (p*q) ≡ 2^(u%t) [MOD 2^t-1] := by
    rw [he,hA,hB]
    calc
      _ = 2^t*((2^t)^(u/t)*2^(u%t)) := by
        rw [← pow_mul,← pow_add _ (t*(u/t)),Nat.div_add_mod]
      _ ≡ 1*((1:ℕ)^(u/t)*2^(u%t)) [MOD 2^t-1] := hX.mul ((hX.pow _).mul_right _)
      _ = _ := by simp
  have hcon := hd.symm.trans hxy
  change D = _
  rcases le_total D (2^(u%t)) with h|h
  · have := (Nat.modEq_iff_dvd' h).mp hcon
    exact (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_dvd_of_lt this (by omega))).antisymm h |>.symm
  · have := (Nat.modEq_iff_dvd' h).mp hcon.symm
    exact (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_dvd_of_lt this (by omega))).antisymm h


private theorem k_pos {p q : ℕ} (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) :
    0 < q%(p-1) := by
  by_contra! hh
  have := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero (show q%(p-1)=0 by omega))
  omega

/-- Equality is impossible when t divides u, even for distant primes. -/
theorem nonzero {p q t u : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hA : a p=2^t) (hB : a q=2^u) (he : a (p*q)=a p*a q) :
    ¬ t ∣ u := by
  intro h
  obtain ⟨_,ha,hr,_⟩ := pred hp hp5 hA
  obtain ⟨_,_,hs,_⟩ := pred hq (by omega) hB
  have hi := exact_gap hp hq hp5 hpq hA hB he
  rw [Nat.mod_eq_zero_of_dvd h,pow_zero] at hi
  have hk := k_pos hq hp5 hpq
  have hm := A211384Prefix.increasing.monotone (show p*q-q%(p-1) ≤ p*q-1 by omega)
  have hn := A211384Prefix.increasing (show p*q-1 < p*q from Nat.sub_lt
    (Nat.mul_pos hp.pos hq.pos) (by decide))
  have h₁ : 2 ∣ a (p*q) := by rw [he]; exact dvd_mul_of_dvd_left ha _
  have h₄ : 4 ∣ p*q-1 := by
    have hr' : p%4=3 := by omega
    have hs' : q%4=3 := by omega
    have hh : p*q%4=1 := by rw [Nat.mul_mod,hr',hs']
    omega
  have h₂ := (show 2 ∣ a 4 by decide).trans (term_dvd h₄)
  omega


private theorem before {p q t u j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hA : a p=2^t) (hB : a q=2^u)
    (he : a (p*q)=a p*a q) (hj : 0 < j) (hjk : j < q%(p-1)) :
    0 < a (p*q)-a (p*q-j) ∧ a (p*q)-a (p*q-j) < 2^(u%t) := by
  have hk := Nat.mod_lt q (show 0 < p-1 by omega)
  have h := exact_gap hp hq hp5 hpq hA hB he
  have hm := Nat.le_mul_of_pos_right p hq.pos
  have hu := A211384Prefix.increasing (show p*q-j < p*q by omega)
  have hl := A211384Prefix.increasing (show p*q-q%(p-1) < p*q-j by omega)
  omega

/-- A divisor of p−1 whose offset lies strictly inside the forced
last interval contributes less than the power-of-two gap. -/
theorem left {p q t u d : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hA : a p=2^t) (hB : a q=2^u) (he : a (p*q)=a p*a q)
    (hd : d ∣ p-1) (hd' : 1 < d) (hj : q%d < q%(p-1)) :
    a d < 2^(u%t) := by
  have hpos : 0 < q%d := by
    by_contra! hh
    have := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero (show q%d=0 by omega))
    have := Nat.le_of_dvd (show 0<p-1 by omega) hd
    omega
  have hi := A211384Prefix.increasing (show p*q-q%(p-1) < p*q-q%d by
    have := Nat.mod_lt q (show 0 < p-1 by omega)
    have := Nat.le_mul_of_pos_right p hq.pos
    omega)
  have h₁ := term_dvd (rem_div (q:=q) (by omega : 1 ≤ p) hd)
  have h₂ := term_dvd (hd.trans (rem_div (q:=q) (by omega : 1 ≤ p) dvd_rfl))
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hi) (Nat.dvd_sub h₁ h₂)
  have hh := exact_gap hp hq hp5 hpq hA hB he
  have := A211384Prefix.increasing (show p*q-q%d < p*q from
    Nat.sub_lt (Nat.mul_pos hp.pos hq.pos) hpos)
  omega


/-- For offsets coming from q−1, reducing both prime powers bounds
a(d) by a power of the same short gap. -/
theorem right {p q t u d : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hA : a p=2^t) (hB : a q=2^u) (he : a (p*q)=a p*a q)
    (hd : d ∣ q-1) (hdp : d ≠ 1) (hdp' : d ≠ p) (hj : p%d < q%(p-1)) :
    a d < (2^(u%t))^(u/t+1) := by
  have hj' : 0 < p%d := by
    by_contra! hh
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero (show p%d=0 by omega))
    omega
  let D := a (p*q)-a (p*q-p%d)
  have hD : 0 < D ∧ D < 2^(u%t) := before hp hq hp5 hpq hA hB he hj' hj
  have hd' : d ∣ p*q-p%d := by rw [mul_comm]; exact rem_div (by omega) hd
  have hD' : D ≡ a (p*q) [MOD a d] := by
    unfold D
    rw [Nat.modEq_iff_dvd' (Nat.sub_le _ _), Nat.sub_sub_self
      (A211384Prefix.increasing.monotone (Nat.sub_le _ _))]
    exact term_dvd hd'
  have hY : a q ≡ 1 [MOD a d] := by
    symm
    rw [OMA.A211384.prime_increment q (by omega) hq,Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel]
    exact term_dvd hd
  have hX : D ≡ a p [MOD a d] := by
    rw [he] at hD'
    exact hD'.trans (by simpa using hY.mul_left (a p))
  have h' : 2^(u%t)*D^(u/t) ≡ 1 [MOD a d] := by
    refine ((hX.pow (u/t)).mul_left (2^(u%t))).trans ?_
    rw [hA,← pow_mul,← pow_add,Nat.mod_add_div,← hB]
    exact hY
  have hx := hD.1
  have hy := hD.2
  have hlarge : 1 < 2^(u%t)*D^(u/t) := by
    have h := Nat.le_mul_of_pos_right (2^(u%t)) (pow_pos hx (u/t))
    omega
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlarge) h'.symm.dvd'
  have hle' := Nat.mul_le_mul_left (2^(u%t)) (Nat.pow_le_pow_left hy.le (u/t))
  rw [pow_succ']
  omega


/-- If p and q have ratio strictly between 4/3 and 2, both half
terms enter the preceding tests. -/
theorem close_pair {p q t u : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hA : a p=2^t) (hB : a q=2^u) (he : a (p*q)=a p*a q)
    (hl : 4*p < 3*q) (hu : q < 2*(p-1)) :
    a ((q-1)/2) < (2^(u%t))^(u/t+1) ∧
    (3*p < 2*q → a ((p-1)/2) < 2^(u%t)) := by
  obtain ⟨_,_,hr,_⟩ := pred hp hp5 hA
  obtain ⟨_,_,hs,_⟩ := pred hq (by omega) hB
  have hk : q%(p-1)=q-(p-1) := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  constructor
  · apply right hp hq hp5 hpq hA hB he (d:=(q-1)/2) ⟨2,by omega⟩ (by omega) (by omega)
    rw [hk,Nat.mod_eq_sub_mod (show (q-1)/2≤p by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · intro h
    apply left hp hq hp5 hpq hA hB he (d:=(p-1)/2) ⟨2,by omega⟩ (by omega)
    rw [hk]
    have := Nat.mod_lt q (show 0<(p-1)/2 by omega)
    omega


private theorem packed {n k d : ℕ} (hd : 0 < d) (hk : 2*d ≤ k) (hn : k ≤ n) :
    a d < a n-a (n-k) := by
  let w := (n-1)/d
  have h₀ : d*w ≤ n-1 := Nat.mul_div_le _ _
  have h₁ : n-1 < d*(w+1) := Nat.lt_mul_div_succ _ hd
  rw [mul_add,mul_one] at h₁
  have h₂ : d*(w-1) = d*w-d := by rw [Nat.mul_sub,mul_one]
  have h₃ := A211384Prefix.increasing.monotone (show n-k ≤ d*(w-1) by omega)
  have h₄ := A211384Prefix.increasing (show d*(w-1) < d*w by omega)
  have h₅ := A211384Prefix.increasing (show d*w < n by omega)
  have h₆ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₄)
    (Nat.dvd_sub (term_dvd (dvd_mul_right d w)) (term_dvd (dvd_mul_right d (w-1))))
  omega

/-- The gap bounds every term through half the index offset, without
any divisibility requirement on its index. -/
theorem interval {p q t u : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hA : a p=2^t) (hB : a q=2^u) (he : a (p*q)=a p*a q) :
    a (q%(p-1)/2) < 2^(u%t) := by
  rw [← exact_gap hp hq hp5 hpq hA hB he]
  have hk := Nat.mod_lt q (show 0<p-1 by omega)
  have hn := Nat.le_mul_of_pos_right p hq.pos
  by_cases h : 0 < q%(p-1)/2
  · exact packed h (by omega) (by omega)
  rw [show q%(p-1)/2=0 by omega, show a 0=0 by decide]
  rw [exact_gap hp hq hp5 hpq hA hB he]
  positivity

/-- At an index dividing the forced endpoint, just one more multiple
inside the interval suffices. -/
theorem endpoint {p q t u d : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hA : a p=2^t) (hB : a q=2^u) (he : a (p*q)=a p*a q)
    (hd : d ∣ p*q-q%(p-1)) (hd' : 0 < d) (hk : d < q%(p-1)) :
    a d < 2^(u%t) := by
  rw [← exact_gap hp hq hp5 hpq hA hB he]
  have hm := Nat.mod_lt q (show 0<p-1 by omega)
  have hn := Nat.le_mul_of_pos_right p hq.pos
  have h₁ := A211384Prefix.increasing (show p*q-q%(p-1) < p*q-q%(p-1)+d by omega)
  have h₂ := A211384Prefix.increasing (show p*q-q%(p-1)+d < p*q by omega)
  have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁)
    (Nat.dvd_sub (term_dvd (dvd_add hd dvd_rfl)) (term_dvd hd))
  omega

end A211384Offsets
