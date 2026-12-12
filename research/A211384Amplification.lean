import A211384Gain

/-!
# Amplification at arbitrary odd indices with a prime-power term

The index is given as a product of primes with multiplicity. Adjoining
each prime preserves divisibility by the product of the corresponding
terms. A strict gap at one subproduct persists. At a unit step, every
common divisor of the shifted primes then contributes a further factor.
-/

namespace A211384Amplification
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

theorem multiply {x p r s : ℕ} (hx : 0 < x) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hr : r.Prime) (hs : a (x*p) = r^s) : a x*a p ∣ a (x*p) := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hr).mp
    (show a x ∣ r^s by rw [← hs]; exact term_dvd (dvd_mul_right ..))
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hr).mp
    (show a p ∣ r^s by rw [← hs]; exact term_dvd (dvd_mul_left ..))
  have h0 : j ≠ 0 := by
    have : p ≤ a p := increasing.id_le p
    rintro rfl
    rw [pow_zero] at hj
    omega
  have hu := OMA.A211384.prime_increment p hp3 hp
  have hc : (a x).Coprime (a (p-1)) := by
    rw [hi]
    apply Nat.Coprime.pow_left
    apply hr.coprime_iff_not_dvd.mpr
    intro hd
    have h : r ∣ a (p-1)+1 := by rw [← hu,hj]; exact dvd_pow_self _ h0
    exact hr.not_dvd_one ((Nat.dvd_add_right hd).mp h)
  have hd := hc.mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_right x (p-1))) (term_dvd (dvd_mul_left (p-1) x))
  have hlt := (Nat.le_of_dvd (positive _ (Nat.mul_pos hx (by omega))) hd).trans_lt
    (increasing (Nat.mul_lt_mul_of_pos_left (show p-1 < p by omega) hx))
  obtain ⟨k,hk⟩ := term_dvd (dvd_mul_right x p)
  rw [hk] at hlt
  have hle : a x*a p ≤ a (x*p) := by
    rw [hu,hk]
    exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left hlt)
  rw [hi,hj,← pow_add,hs] at hle ⊢
  exact pow_dvd_pow r ((Nat.pow_le_pow_iff_right hr.one_lt).mp hle)

private theorem products {x d r : ℕ} (hx : 0 < x) (hr : r.Prime)
    (l : List ℕ) (hl : ∀ p ∈ l, p.Prime ∧ 3 ≤ p ∧ d ∣ p-1) {s : ℕ}
    (hs : a (x*l.prod) = r^s) :
    a x * (l.map a).prod ∣ a (x*l.prod) ∧
    1 ≡ l.prod [MOD d] ∧ 1 ≡ (l.map a).prod [MOD a d] := by
  induction l generalizing s with
  | nil => simp [Nat.ModEq]
  | cons p l ih =>
    obtain ⟨hp,hp3,hpd⟩ := hl p List.mem_cons_self
    have htail : ∀ q ∈ l, q.Prime ∧ 3 ≤ q ∧ d ∣ q-1 :=
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hpos := List.prod_pos (s:=l) (fun q hq => (htail q hq).1.pos)
    rw [List.prod_cons,show x*(p*l.prod)=x*l.prod*p by ring] at hs ⊢
    obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp
      (show a (x*l.prod) ∣ r^s by rw [← hs]; exact term_dvd (dvd_mul_right ..))
    obtain ⟨hdiv,h₁,h₂⟩ := ih htail ht
    have h₃ := multiply (Nat.mul_pos hx hpos) hp hp3 hr hs
    have hp' := OMA.A211384.prime_increment p hp3 hp
    have hu := (Nat.modEq_iff_dvd' hp.one_lt.le).mpr hpd
    have hv : 1 ≡ a p [MOD a d] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ a p)).mpr
      (by rw [hp',Nat.add_sub_cancel]; exact term_dvd hpd)
    rw [List.map_cons,List.prod_cons]
    refine ⟨?_,by simpa using hu.mul h₁,by simpa using hv.mul h₂⟩
    rw [show a x*(a p*(l.map a).prod) = a x*(l.map a).prod*a p by ring]
    exact (mul_dvd_mul hdiv (dvd_refl _)).trans h₃

theorem amplify {x d w : ℕ} (hx : 0 < x) (hw : w < a x) (hd : w ∣ a x)
    (hx' : 1 ≡ x [MOD d]) (hw' : 1 ≡ w [MOD a d])
    (l : List ℕ) (hl : ∀ p ∈ l, p.Prime ∧ 3 ≤ p ∧ d ∣ p-1)
    (hn : IsPrimePow (a (x*l.prod))) (hu : a (x*l.prod) = a (x*l.prod-1)+1) :
    (a d+1)*(w*(l.map a).prod) ≤ a (x*l.prod) := by
  obtain ⟨r,s,hr,_,hs⟩ := (isPrimePow_nat_iff _).mp hn
  obtain ⟨hdv,h₁,h₂⟩ := products hx hr l hl hs.symm
  have hpos := List.prod_pos (s:=l) (fun q hq => (hl q hq).1.pos)
  have hdn := (Nat.modEq_iff_dvd' (show 1 ≤ x*l.prod from Nat.mul_pos hx hpos)).mp
    (by simpa using hx'.mul h₁ : 1 ≡ x*l.prod [MOD d])
  have hval : 1 ≡ a (x*l.prod) [MOD a d] := by
    apply (Nat.modEq_iff_dvd' (by omega : 1 ≤ a (x*l.prod))).mpr
    rw [hu,Nat.add_sub_cancel]
    exact term_dvd hdn
  have hlt := (Nat.mul_lt_mul_of_pos_right hw (show 0 < (l.map a).prod by
    apply List.prod_pos
    intro y hy
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    exact positive q (hl q hq).1.pos)).trans_le (Nat.le_of_dvd (positive _ (Nat.mul_pos hx hpos)) hdv)
  obtain ⟨k,hk⟩ := (mul_dvd_mul hd (dvd_refl _)).trans hdv
  rw [hk,mul_comm _ k] at hlt hval ⊢
  have hk1 := Nat.lt_of_mul_lt_mul_right (show 1*(w*(l.map a).prod)<k*(w*(l.map a).prod)
    from (one_mul _).trans_lt hlt)
  have hh : 1 ≡ k [MOD a d] := hval.trans
    (by simpa using (Nat.ModEq.refl k).mul (hw'.mul h₂).symm)
  have hk2 := Nat.le_of_dvd (show 0 < k-1 by omega) ((Nat.modEq_iff_dvd' hk1.le).mp hh)
  exact Nat.mul_le_mul_right _ (by omega)

/-- The two distinguished primes need not themselves give a unit step.
The remaining list can include either prime again. -/
theorem mixed {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hp' : p ≤ 2435)
    (hdp : d ∣ p-1) (hdq : d ∣ q-1)
    (l : List ℕ) (hl : ∀ t ∈ l, t.Prime ∧ 3 ≤ t ∧ d ∣ t-1)
    (hn : IsPrimePow (a (p*q*l.prod)))
    (hu : a (p*q*l.prod) = a (p*q*l.prod-1)+1) :
    (a d+1)*(a p*a q*(l.map a).prod) ≤ a (p*q*l.prod) := by
  have hpd := (dvd_mul_right p q).trans (dvd_mul_right (p*q) l.prod)
  have hqd := (dvd_mul_left q p).trans (dvd_mul_right (p*q) l.prod)
  have hlt := A211384FirstRatio.strict hn hp hq hpd hqd hpq hp5 hp'
  have hm (i : ℕ) (hi : i.Prime) (hi3 : 3 ≤ i) (hd : d ∣ i-1) :
      1 ≡ i [MOD d] ∧ 1 ≡ a i [MOD a d] := by
    have hh := OMA.A211384.prime_increment i hi3 hi
    exact ⟨(Nat.modEq_iff_dvd' hi.one_lt.le).mpr hd,
      (Nat.modEq_iff_dvd' (by omega : 1 ≤ a i)).mpr
        (by rw [hh,Nat.add_sub_cancel]; exact term_dvd hd)⟩
  obtain ⟨hp₁,hp₂⟩ := hm p hp (by omega) hdp
  obtain ⟨hq₁,hq₂⟩ := hm q hq (by omega) hdq
  refine amplify (Nat.mul_pos hp.pos hq.pos) hlt ?_
    (by simpa using hp₁.mul hq₁) (by simpa using hp₂.mul hq₂) l hl hn hu
  obtain ⟨r,s,hr,_,hs⟩ := (isPrimePow_nat_iff _).mp hn
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp
    (show a (p*q) ∣ r^s by rw [hs]; exact term_dvd (dvd_mul_right ..))
  exact multiply hp.pos hq (by omega) hr ht

theorem odd_product {n : ℕ} (hn : 1 < n) (ho : Odd n) (hp : IsPrimePow (a n)) :
    (n.primeFactorsList.map a).prod ∣ a n := by
  have hl : ∀ p ∈ n.primeFactorsList, p.Prime ∧ 3 ≤ p ∧ 1 ∣ p-1 := by
    intro p hp'
    obtain ⟨hpr,hd⟩ := (Nat.mem_primeFactorsList (show n≠0 by omega)).mp hp'
    have h2 : p ≠ 2 := by
      intro he
      rw [he] at hd
      obtain ⟨d,hd'⟩ := ho
      omega
    have := hpr.two_le
    exact ⟨hpr,by omega,one_dvd _⟩
  obtain ⟨r,s,hr,_,hs⟩ := (isPrimePow_nat_iff _).mp hp
  have hprod := Nat.prod_primeFactorsList (show n≠0 by omega)
  have h := (products (by decide : 0 < 1) hr n.primeFactorsList hl
    (s:=s) (by rw [one_mul,hprod,hs])).1
  rwa [show a 1=1 by decide,one_mul,one_mul,hprod] at h

end A211384Amplification
