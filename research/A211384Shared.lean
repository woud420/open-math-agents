import A211384Powers

/-!
# Shared prime divisors of three predecessors in A211384

At a common prime-power term a(n) = r^s with a unit increment,
the part of a(n−1) supported on a(p−1) and a(q−1) is small for
any two distinct odd primes p,q properly dividing n.
-/

namespace A211384Shared
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

private theorem lift_odd {r s t l j : ℕ} (hr : 1 < r) (hs : 0 < s)
    (hl : l.Prime) (ho : Odd l) (hd : l ∣ r^t-1) (hj : l^j ∣ r^s-1) (hj0 : j ≠ 0) :
    l^j ∣ (r^(s.gcd t)-1)*s := by
  let d := s.gcd t
  have d0 : 0 < d := Nat.gcd_pos_of_pos_left _ hs
  have ds : d ∣ s := Nat.gcd_dvd_left _ _
  let k := s/d
  have dk : d*k = s := Nat.mul_div_cancel' ds
  have k0 : 0 < k := Nat.pos_of_mul_pos_left (show 0 < d*k by omega)
  have r1 : 1 < r^d := one_lt_pow₀ hr d0.ne'
  have r2 : 1 < r^s := one_lt_pow₀ hr hs.ne'
  have ld : l ∣ r^d-1 := by
    rw [show d = s.gcd t by rfl, ← Nat.pow_sub_one_gcd_pow_sub_one]
    exact Nat.dvd_gcd ((dvd_pow_self l hj0).trans hj) hd
  have lx : ¬ l ∣ r^d := by
    intro h
    have hh := Nat.dvd_sub h ld
    rw [show r^d - (r^d - 1) = 1 by omega] at hh
    exact hl.not_dvd_one hh
  have : Fact l.Prime := ⟨hl⟩
  have hv := padicValNat.pow_sub_pow ho r1 ld lx k0.ne'
  rw [one_pow, ← pow_mul, dk, ← padicValNat.mul (by omega : r^d-1 ≠ 0) k0.ne'] at hv
  have hle := (padicValNat_dvd_iff_le (by omega : r^s-1 ≠ 0)).mp hj
  rw [hv] at hle
  have h : l^j ∣ (r^d-1)*k :=
    (padicValNat_dvd_iff_le (Nat.mul_ne_zero (by omega) k0.ne')).mpr hle
  exact h.trans (Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd ds))

private theorem lift_two {r s j : ℕ} (hr : 1 < r) (hs : 0 < s)
    (hj : 2^j ∣ r^s-1) (hj0 : j ≠ 0) : 2^j ∣ (r^2-1)*s := by
  have r1 : 1 < r^s := one_lt_pow₀ hr hs.ne'
  have hodd : ¬ 2 ∣ r := by
    intro h
    have h₁ := h.trans (dvd_pow_self r hs.ne')
    have h₂ := (dvd_pow_self 2 hj0).trans hj
    omega
  have hsd : s ∣ s*2 := dvd_mul_right _ _
  have h₁ : 1 < r^(s*2) := one_lt_pow₀ hr (by omega)
  have hv := padicValNat.pow_two_sub_one hr hodd (by omega : s*2 ≠ 0)
    (by rw [even_iff_two_dvd]; exact dvd_mul_left _ _)
  rw [padicValNat.mul hs.ne' (by decide : 2 ≠ 0), padicValNat.self (by decide : 1 < 2)] at hv
  have hle := (padicValNat_dvd_iff_le (by omega : r^(s*2)-1 ≠ 0)).mp
    (hj.trans (Nat.pow_sub_one_dvd_pow_sub_one r hsd))
  rw [show r^2-1 = (r+1)*(r-1) by simpa using Nat.pow_two_sub_pow_two r 1]
  have hm : (r+1)*(r-1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  apply (padicValNat_dvd_iff_le (Nat.mul_ne_zero hm hs.ne')).mpr
  rw [padicValNat.mul hm hs.ne', padicValNat.mul (by omega : r+1 ≠ 0) (by omega : r-1 ≠ 0)]
  omega

def shared (r s t u : ℕ) : ℕ :=
  ((r^(s.gcd t)-1).lcm (r^(s.gcd u)-1)).lcm (r^2-1)

theorem divisor {r s t u x : ℕ} (hr : 1 < r) (hs : 0 < s) (hx : x ∣ r^s-1)
    (hc : ∀ l : ℕ, l.Prime → l ∣ x → l ∣ (r^t-1)*(r^u-1)) :
    x ∣ shared r s t u * s := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro l j hl hj
  by_cases h : j = 0
  · simp [h]
  by_cases he : l = 2
  · subst l
    exact (lift_two hr hs (hj.trans hx) h).trans
      (mul_dvd_mul (Nat.dvd_lcm_right _ _) dvd_rfl)
  rcases hl.dvd_mul.mp (hc _ hl ((dvd_pow_self l h).trans hj)) with hd|hd
  · exact (lift_odd hr hs hl (hl.odd_of_ne_two he) hd (hj.trans hx) h).trans
      (mul_dvd_mul ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)) dvd_rfl)
  · exact (lift_odd hr hs hl (hl.odd_of_ne_two he) hd (hj.trans hx) h).trans
      (mul_dvd_mul ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)) dvd_rfl)

private theorem proper {s t : ℕ} (h : 0 < t) (hh : t < s) :
    2*(s.gcd t) = s ∨ 3*(s.gcd t) ≤ s := by
  have he := Nat.gcd_le_right s h
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_left s t
  rcases Nat.lt_or_ge k 3 with hl|hl
  · interval_cases k <;> norm_num at hk <;> omega
  · exact Or.inr ((Nat.mul_le_mul_right _ hl).trans (by rw [mul_comm]; exact hk.ge))

private theorem half {s d e : ℕ} (hd : 2*d = s) (he : e ∣ s) (he' : e < s) :
    3*(d+e) ≤ 2*s+3*(d.gcd e) := by
  have hg : e ∣ 2*(d.gcd e) := by
    rw [← Nat.gcd_mul_left,hd]
    exact Nat.dvd_gcd he (dvd_mul_left _ _)
  have hs : 0 < s := by omega
  have hd0 : 0 < d := by omega
  have hc := Nat.gcd_pos_of_pos_left e hd0
  have hd' := Nat.gcd_dvd_right d e
  have he0 := Nat.pos_of_dvd_of_pos he hs
  obtain ⟨k,hk⟩ := hd'
  have hke := Nat.le_of_dvd (show 0 < 2*(d.gcd e) by omega) hg
  by_cases h : k ≤ 1
  · have := Nat.mul_le_mul_left (d.gcd e) h
    omega
  have ek : e = 2*(d.gcd e) := by
    have := Nat.mul_le_mul_left (d.gcd e) (show 2 ≤ k by omega)
    omega
  obtain ⟨m,hm⟩ := he
  by_cases hm3 : m < 3
  · have : m ≠ 2 := by
      intro h2
      rw [h2] at hm
      have ee : d = e := by omega
      rw [ee,Nat.gcd_self] at ek
      omega
    interval_cases m <;> norm_num at hm <;> omega
  have := Nat.mul_le_mul_left e (show 3 ≤ m by omega)
  omega

private theorem exponents {s d e : ℕ} (h : 3 ≤ s) (hd : d ∣ s) (he : e ∣ s)
    (h1 : 2*d = s ∨ 3*d ≤ s) (h2 : 2*e = s ∨ 3*e ≤ s) :
    3*(d+e) ≤ 2*s+3*(d.gcd e) ∧
      (2 ∣ d ∨ 2 ∣ e ∨ 3*(d+e+1) ≤ 2*s+3*(d.gcd e)) := by
  have hd0 := Nat.pos_of_dvd_of_pos hd (by omega : 0 < s)
  have hc := Nat.gcd_pos_of_pos_left e hd0
  constructor
  · rcases h1 with h1|h1
    · exact half h1 he (by omega)
    rcases h2 with h2|h2
    · rw [Nat.gcd_comm]; simpa [add_comm] using half h2 hd (by omega)
    omega
  by_cases d2 : 2 ∣ d
  · exact Or.inl d2
  by_cases e2 : 2 ∣ e
  · exact Or.inr (Or.inl e2)
  right; right
  rcases h1 with h1|h1
  · have he' : e ∣ d := ((Nat.prime_two.coprime_iff_not_dvd.mpr e2).symm).dvd_of_dvd_mul_left
      (by rw [h1]; exact he)
    rw [Nat.gcd_eq_right he']
    omega
  rcases h2 with h2|h2
  · have hd' : d ∣ e := ((Nat.prime_two.coprime_iff_not_dvd.mpr d2).symm).dvd_of_dvd_mul_left
      (by rw [h2]; exact hd)
    rw [Nat.gcd_eq_left hd']
    omega
  omega

private theorem initial_bound {r d e : ℕ} (hr : 1 < r) (hd : 0 < d) (he : 0 < e) :
    ((r^d-1).lcm (r^e-1)) * r^(d.gcd e) < 2 * r^(d+e) := by
  have rd := one_lt_pow₀ hr hd.ne'
  have re := one_lt_pow₀ hr he.ne'
  have hg := one_lt_pow₀ hr (Nat.gcd_pos_of_pos_left e hd).ne'
  calc
    _ ≤ ((r^d-1).lcm (r^e-1)) * (2 * (r^(d.gcd e)-1)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 2 * ((r^d-1)*(r^e-1)) := by
      rw [mul_left_comm,← Nat.pow_sub_one_gcd_pow_sub_one,Nat.lcm_mul_gcd]
    _ < 2 * (r^d * r^e) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)) (by decide)
    _ = 2 * r^(d+e) := by rw [pow_add]

private theorem bound2 {r d e : ℕ} (hr : 1 < r) (hd : 0 < d) (he : 0 < e) :
    (((r^d-1).lcm (r^e-1)).lcm (r^2-1)) * r^(d.gcd e) < 4 * r^(d+e+1) := by
  let L := (r^d-1).lcm (r^e-1)
  have rd := one_lt_pow₀ hr hd.ne'
  have re := one_lt_pow₀ hr he.ne'
  have hp : 0 < L := Nat.lcm_pos (by omega) (by omega)
  have hrL : r-1 ∣ L := (show r-1 ∣ r^d-1 by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one r (one_dvd d)).trans (Nat.dvd_lcm_left _ _)
  have hm : r^2-1 ∣ (r+1)*L := by
    rw [show r^2-1 = (r+1)*(r-1) by simpa using Nat.pow_two_sub_pow_two r 1]
    exact Nat.mul_dvd_mul_left _ hrL
  have hle : L.lcm (r^2-1) ≤ (r+1)*L :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) hp) (Nat.lcm_dvd (dvd_mul_left ..) hm)
  calc
    _ ≤ ((r+1)*L) * r^(d.gcd e) := Nat.mul_le_mul_right _ hle
    _ < (2*r)*(2*r^(d+e)) := by
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (initial_bound hr hd he)
    _ = 4*r^(d+e+1) := by rw [pow_succ]; ring

private theorem combine {r L a b s : ℕ} (hr : 1 < r) (h : 3*b ≤ 2*s+3*a)
    (hl : L * r^a < 4 * r^b) : L^3 < 4^3 * (r^s)^2 := by
  apply Nat.lt_of_mul_lt_mul_right (a := (r^a)^3)
  calc
    _ = (L*r^a)^3 := by rw [mul_pow]
    _ < (4*r^b)^3 := Nat.pow_lt_pow_left hl (by decide)
    _ = 4^3 * r^(3*b) := by rw [mul_pow, ← pow_mul, mul_comm b]
    _ ≤ 4^3 * r^(2*s+3*a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
    _ = 4^3 * (r^s)^2 * (r^a)^3 := by
      rw [pow_add,mul_comm 2 s,mul_comm 3 a,pow_mul,pow_mul, mul_assoc]

theorem shared_bound {r s t u : ℕ} (hr : 1 < r) (ht : 0 < t) (htu : t < u) (hus : u < s) :
    (shared r s t u)^3 < 4^3 * (r^s)^2 := by
  let d := s.gcd t
  let e := s.gcd u
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have he : 0 < e := Nat.gcd_pos_of_pos_left _ (by omega)
  have h1 : 2*d = s ∨ 3*d ≤ s := proper ht (by omega)
  have h2 : 2*e = s ∨ 3*e ≤ s := proper (by omega) hus
  obtain ⟨h3, h⟩ := exponents (by omega) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) h1 h2
  have h4 : ((r^d-1).lcm (r^e-1)) * r^(d.gcd e) < 4 * r^(d+e) := by
    have := initial_bound hr hd he
    omega
  change (((r^d-1).lcm (r^e-1)).lcm (r^2-1))^3 < _
  rcases h with h|h|h
  · rw [Nat.lcm_eq_left ((Nat.pow_sub_one_dvd_pow_sub_one r h).trans
      (Nat.dvd_lcm_left _ _))]
    exact combine hr h3 h4
  · rw [Nat.lcm_eq_left ((Nat.pow_sub_one_dvd_pow_sub_one r h).trans
      (Nat.dvd_lcm_right _ _))]
    exact combine hr h3 h4
  · exact combine hr h (bound2 hr hd he)

private theorem split {X C : ℕ} (hx : 0 < X) :
    ∃ x y : ℕ, X = x*y ∧ y.Coprime C ∧
      ∀ l : ℕ, l.Prime → l ∣ x → l ∣ C := by
  classical
  let S := X.divisors.filter fun x => ∀ l : ℕ, l.Prime → l ∣ x → l ∣ C
  have hs : S.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hx.ne'⟩,
      fun l hl hd => False.elim (hl.not_dvd_one hd)⟩⟩
  obtain ⟨x,hm,hmx⟩ := Finset.exists_max_image S id hs
  obtain ⟨hd,hc⟩ := Finset.mem_filter.mp hm
  obtain ⟨y,hy⟩ := (Nat.mem_divisors.mp hd).1
  have hx0 := Nat.pos_of_mul_pos_right (hy ▸ hx : 0 < x*y)
  refine ⟨x,y,hy,Nat.coprime_of_dvd ?_,hc⟩
  intro l hl hly hlC
  have hxy : x*l ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨by rw [hy]; exact Nat.mul_dvd_mul_left x hly,hx.ne'⟩,by
      intro p hp hd
      rcases hp.dvd_mul.mp hd with hp'|hp'
      · exact hc p hp hp'
      exact hp'.trans hlC⟩
  exact (show x < x*l by simpa using Nat.mul_lt_mul_of_pos_left hl.one_lt hx0).not_ge
    (hmx (x*l) hxy)

private theorem limit {s : ℕ} (hs : 329 ≤ s) : (5*s)^30 < 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide +kernel
  | succ s hs ih =>
    have h1 : 329*(5*(s+1)) ≤ 330*(5*s) := by omega
    have h2 : (330:ℕ)^30 < 2*329^30 := by decide +kernel
    apply Nat.lt_of_mul_lt_mul_left (a:=329^30)
    calc
      _ = (329*(5*(s+1)))^30 := by rw [← mul_pow]
      _ ≤ (330*(5*s))^30 := Nat.pow_le_pow_left h1 30
      _ < (2*329^30)*(2^s) := by rw [mul_pow]; exact Nat.mul_lt_mul_of_lt_of_lt h2 ih
      _ = 329^30*2^(s+1) := by rw [pow_succ]; ring

private theorem large {r s t u x y : ℕ} (hr : 1 < r)
    (ht : 0 < t) (htu : t < u) (hus : u < s)
    (hx : x ∣ shared r s t u * s) (hxy : r^s-1=x*y) (hmax : 2^329 ≤ r^s) :
    (r^s)^3 < y^10 := by
  have h5 : (5*s)^30 < r^s := by
    rcases le_total 329 s with h|h
    · exact (limit h).trans_le (Nat.pow_le_pow_left hr s)
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 h) 30).trans_lt
      ((limit (le_refl _)).trans_le hmax)
  have hp : 5 ≤ r^s := (by decide +kernel : 5 ≤ (2:ℕ)^329).trans hmax
  have hp0 : 0 < r^s := by omega
  have hs0 : 0 < s := by omega
  have had : 0 < shared r s t u := by
    have ha (b : ℕ) : 0 < r^(s.gcd b)-1 :=
      Nat.sub_pos_of_lt (one_lt_pow₀ hr (Nat.gcd_pos_of_pos_left b hs0).ne')
    exact Nat.lcm_pos (Nat.lcm_pos (ha _) (ha _))
      (Nat.sub_pos_of_lt (one_lt_pow₀ hr (by decide)))
  have hy0 := Nat.pos_of_mul_pos_left (show 0 < x*y by omega)
  have hy : r^s < (5*s*y)^3 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=4^3*(r^s)^2)
    calc
      _ = (4*r^s)^3 := by ring
      _ ≤ (5*(x*y))^3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (5*((shared r s t u*s)*y))^3 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.mul_pos had hs0) hx))) _
      _ = (shared r s t u)^3*(5*s*y)^3 := by ring
      _ < 4^3*(r^s)^2*(5*s*y)^3 := Nat.mul_lt_mul_of_pos_right
        (shared_bound hr ht htu hus) (by positivity)
  apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
  apply Nat.lt_of_mul_lt_mul_left (a:=r^s)
  calc
    _ = (r^s)^10 := by ring
    _ < ((5*s*y)^3)^10 := Nat.pow_lt_pow_left hy (by decide)
    _ = (5*s)^30 * (y^10)^3 := by rw [← pow_mul,← pow_mul,show 3*10=30 by decide,
      mul_pow]
    _ < r^s * (y^10)^3 := Nat.mul_lt_mul_of_pos_right h5 (by positivity)

/-- More than three tenths of the bit length of a(n) must be supplied
by factors of a(n−1) coprime to both a(p−1) and a(q−1). -/
theorem pair {n p q : ℕ} (hn : IsPrimePow (a n)) (hu : a n = a (n-1)+1)
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqn : q < n)
    (hpd : p ∣ n) (hqd : q ∣ n) :
    ∃ y : ℕ, y ∣ a (n-1) ∧ y.Coprime (a (p-1)*a (q-1)) ∧ (a n)^3 < y^10 := by
  have hq' := A211384Powers.unique hn hp hq hp3 hpq hpd hqd
  obtain ⟨r,s,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hn
  have hmax : 2^329 ≤ r^s := by
    rw [he]
    apply le_trans _ (A211384Prefix.increasing.monotone (by omega : 125000 ≤ n))
    rw [← A211384Pairs.checked.1]
    decide +kernel
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp (show a p ∣ r^s by rw [he]; exact term_dvd hpd)
  obtain ⟨u,_,hu'⟩ := (Nat.dvd_prime_pow hr).mp (show a q ∣ r^s by rw [he]; exact term_dvd hqd)
  have ht0 : 0 < t := by
    have : p ≤ a p := A211384Prefix.increasing.id_le p
    by_contra! hl
    rw [show t=0 by omega,pow_zero] at ht
    omega
  have htu := (Nat.pow_lt_pow_iff_right hr.one_lt).mp
    (show r^t < r^u by rw [← ht,← hu']; exact A211384Prefix.increasing hpq)
  have hus := (Nat.pow_lt_pow_iff_right hr.one_lt).mp
    (show r^u < r^s by rw [← hu',he]; exact A211384Prefix.increasing hqn)
  have hx : a (n-1) = r^s - 1 := by omega
  have hy : a (p-1) = r^t - 1 := by rw [← ht,OMA.A211384.prime_increment _ hp3 hp]; omega
  have hz : a (q-1) = r^u - 1 := by rw [← hu',OMA.A211384.prime_increment _ (by omega) hq]; omega
  rw [hx,hy,hz,← he]
  obtain ⟨x,y,hxy,hc,hd⟩ := split (C:=(r^t-1)*(r^u-1)) (X:=r^s-1)
    (Nat.sub_pos_of_lt (one_lt_pow₀ hr.one_lt (by omega)))
  exact ⟨y,by rw [hxy]; exact dvd_mul_left ..,hc,
    large hr.one_lt ht0 htu hus (divisor hr.one_lt (by omega) ⟨y,hxy⟩ hd) hxy hmax⟩

end A211384Shared
