import A211384Orders

/-!
# Orders at the previous term in OEIS A211384

If 2^n = k*y+z, powers of the small residue z provide successively
stronger tests for the order of 2 modulo y. The two ends of each interval
of length n give complementary tests. Only the residue 1 requires a
separate argument.
-/

namespace A211384Intervals

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Orders Finset

/-- Rule out a return of the residue 1 anywhere in the interval
(h*n, (h+1)*n]. The size test uses z^h, not k^h. -/
theorem no_return {y n k z t h : ℕ} (hz : Odd z) (hz1 : 1 < z)
    (hzk : z < y) (he : 2^n = k*y+z) (hsize : k*z^h < y)
    (hres : z^(h+1) < y) (hlo : h*n < t) (hhi : t ≤ (h+1)*n) : ¬ 2^t ≡ 1 [MOD y] := by
  intro ht
  have hm : 2^n ≡ z [MOD y] := by rw [he]; simp [Nat.ModEq, Nat.add_mod]
  let d := t-h*n
  let e := (h+1)*n-t
  have hs : (h+1)*n = h*n+n := by ring
  have hd : 0 < d := by unfold d; omega
  have hde : d+e = n := by unfold d e; omega
  by_cases hsmall : 2^e < y
  · have hu : 2^e ≡ z^(h+1) [MOD y] := by
      calc
        2^e ≡ 2^t * 2^e [MOD y] := by simpa using ht.symm.mul_right (2^e)
        _ = (2^n)^(h+1) := by
          rw [← pow_add,← pow_mul, mul_comm n, show t+e = (h+1)*n by unfold e; omega]
        _ ≡ z^(h+1) [MOD y] := hm.pow _
    have heq := hu.eq_of_lt_of_lt hsmall hres
    have hodd : Odd (z^(h+1)) := hz.pow
    rw [← heq, Nat.odd_iff] at hodd
    have : e = 0 := by
      by_contra hne
      have := dvd_pow_self 2 hne
      omega
    rw [‹e = 0›,pow_zero] at heq
    exact (one_lt_pow₀ hz1 (Nat.succ_ne_zero h)).ne heq
  · have hdk : 2^d ≤ k := by
      by_contra! hbad
      have hprod := Nat.mul_le_mul (show k+1 ≤ 2^d from hbad) (le_of_not_gt hsmall)
      rw [← pow_add,hde,he, Nat.add_mul,one_mul] at hprod
      omega
    have hl : 2^d*z^h ≡ 1 [MOD y] := by
      calc
        2^d*z^h ≡ 2^d*(2^n)^h [MOD y] := (hm.pow h).symm.mul_left _
        _ = 2^t := by
          rw [← pow_mul,← pow_add,mul_comm n, show d+h*n=t by unfold d; omega]
        _ ≡ 1 [MOD y] := ht
    have hlt := lt_of_le_of_lt (Nat.mul_le_mul_right (z^h) hdk) hsize
    have hgt := (Nat.one_lt_two_pow hd.ne').trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < z) h))
    exact hgt.ne' (hl.eq_of_lt_of_lt hlt (by omega))

/-- For every admissible h, an odd nontrivial remainder forces the
order strictly beyond the first h+1 intervals. -/
theorem amplified {y n k z h : ℕ} (hy : Odd y) (hz : Odd z) (hz1 : 1 < z)
    (hzk : z < y) (he : 2^n = k*y+z) (hsize : k*z^h < y)
    (hres : z^(h+1) < y) :
    (h+1)*n < orderOf (2 : ZMod y) := by
  let t := orderOf (2 : ZMod y)
  have hpos : 0 < t := by
    have h : (2:ZMod y)^y.totient = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (Nat.ModEq.pow_totient hy.coprime_two_left)
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_iff_pow_eq_one.mpr h)
      (Nat.totient_pos.mpr hy.pos)
  have ht : 2^t ≡ 1 [MOD y] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [t]
  induction h with
  | zero =>
    exact lt_of_not_ge fun hl => no_return hz hz1 hzk he hsize hres
      (by simpa using hpos : 0*n < t) hl ht
  | succ h ih =>
    have hle : k*z^h < y := (Nat.mul_le_mul_left k
      (Nat.pow_le_pow_right (by omega : 0 < z) (Nat.le_succ h))).trans_lt hsize
    exact lt_of_not_ge fun hl => no_return hz hz1 hzk he hsize hres
      (ih hle ((Nat.pow_le_pow_right (by omega : 0 < z) (Nat.le_succ (h+1))).trans_lt hres)) hl ht

/-- Applied to the two primes b, p=2*b+1. In the exceptional case
the order is exact and a b has a geometric sum representation. -/
theorem alternatives {p b j r y k h : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j) (hy : Odd y)
    (hr : a (b-1) = 2^r*y) (hk : a (p-1) = k*a b)
    (hsize : k * ((k+1)/2^r)^h < y) :
    (h+1)*(2*j-r) < orderOf (2 : ZMod y) ∨
    (orderOf (2 : ZMod y) = 2*j-r ∧ k+1 = 2^r ∧
      ∃ s m : ℕ, 0 < s ∧ 4 ≤ m ∧ m % 3 = 1 ∧ j = s*m ∧ k+1 = 4^s ∧
        a b = ∑ i ∈ range m, (4^s)^i ∧ Nat.gcd k (a (b-1)) ∣ m-1) := by
  obtain ⟨hr0,hrj,_,z,hz,hkz,hn,ht⟩ := predecessor hp hb hb3 he hj hy hr hk
  have hz0 := hz.pos
  have hv : (k+1)/2^r = z := by
    rw [hkz,Nat.mul_div_cancel_left _ (by positivity)]
  rw [hv] at hsize
  have hky := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hz0 h)) hsize
  by_cases hz1 : z = 1
  · right
    have hm : 2^(2*j-r) ≡ 1 [MOD y] := by rw [hn,hz1]; simp [Nat.ModEq,Nat.add_mod]
    have hdiv : orderOf (2:ZMod y) ∣ 2*j-r :=
      orderOf_dvd_iff_pow_eq_one.mpr (by
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm)
    have ht' := le_antisymm (Nat.le_of_dvd (by omega) hdiv) (ht hky).1
    exact ⟨ht',(ht hky).2 ht',exceptional_sum hp hb hb3 he hj hy hr hk hky ht'⟩
  · left
    have hzk : z ≤ k := by
      have := Nat.mul_le_mul_right z (show 2 ≤ 2^r from Nat.one_lt_two_pow hr0.ne')
      omega
    refine amplified hy hz (by omega) (by omega) hn hsize ?_
    rw [pow_succ']
    exact (Nat.mul_le_mul_right _ hzk).trans_lt hsize

/-- Subtracting an even c from the divisor x keeps the modulus odd.
The new residue k*c+1 is odd and strictly above 1, eliminating the
geometric-sum exception even when the halfway index is composite. -/
theorem even_shift {x j k c h : ℕ} (ho : Odd x) (h4 : 4^j = k*x+1)
    (hk : 0 < k) (hc : 0 < c) (he : Even c) (hsize : (k*c+1)^(h+1) < x-c) :
    (h+1)*(2*j) < orderOf (2 : ZMod (x-c)) := by
  have hlt : c ≤ x := by omega
  have hy : Odd (x-c) := by
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff] at ho ⊢
    omega
  have hz : Odd (k*c+1) := (he.mul_left k).add_one
  have hz1 : 1 < k*c+1 := by have := Nat.mul_pos hk hc; omega
  have heq : 2^(2*j) = k*(x-c)+(k*c+1) := by
    rw [pow_mul,show (2:ℕ)^2 = 4 by decide,h4,← Nat.add_assoc,← Nat.mul_add,Nat.sub_add_cancel hlt]
  have hzy := (Nat.le_self_pow (Nat.succ_ne_zero h) _).trans_lt hsize
  refine amplified hy hz hz1 hzy heq ?_ hsize
  rw [pow_succ'] at hsize
  exact (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right k hc).trans (Nat.le_succ _))).trans_lt hsize

/-- The quotient bound and the period use only terms through b. If the
quotient bound is small enough, the exponent agrees with the period
even after discarding multiplicities in a b. Every admissible even shift
forces a large order, independently of the primality of b. -/
theorem earlier {p b j c h : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (he : p = 2*b+1)
    (hj : a p = 4^j) (hc : 0 < c) (hce : Even c)
    (hs : (A211384Research.envelope b b / a b * c+1)^(h+1) < a b-c) :
    period (a b) = j ∧ (h+1)*(2*j) < orderOf (2 : ZMod (a b-c)) ∧
      64 * period (a b)^3 ≤ p^4 := by
  have h5 : 5 ≤ p := by omega
  have hpp := OMA.A211384.prime_increment p (by omega) hp
  have hm := A211384Research.envelope_bound b b hb
  rw [show b+b=p-1 by omega] at hm
  have ha := A211384Research.positive b (by omega)
  obtain ⟨k,hk⟩ := term_dvd (show b ∣ p-1 from ⟨2,by omega⟩)
  rw [mul_comm] at hk
  have h4 : 4^j = k*a b+1 := by rw [← hj,hpp,hk]
  have hk0 : 0 < k := Nat.pos_of_mul_pos_right
    (hk ▸ A211384Research.positive (p-1) (by omega))
  have hkle : k ≤ A211384Research.envelope b b / a b :=
    (Nat.le_div_iff_mul_le ha).mpr (hk.symm.trans_le hm)
  have hsize := (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right c hkle) 1) (h+1)).trans_lt hs
  have hodd : Odd (a b) := by
    have hj0 : 0 < j := by
      by_contra! hz
      rw [show j = 0 by omega,pow_zero] at h4
      have := Nat.mul_pos hk0 ha
      omega
    have h2 : 2 ∣ 4^j := dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self 4 hj0.ne')
    have heven : ¬ 2 ∣ a b := by
      intro h
      have := dvd_mul_of_dvd_right h k
      omega
    exact Nat.odd_iff.mpr (by omega)
  have hsmall : A211384Research.envelope b b + 1 ≤ (a b)^2 := by
    have hq := (Nat.le_self_pow (Nat.succ_ne_zero h) _).trans_lt hs
    have := Nat.le_mul_of_pos_right (A211384Research.envelope b b / a b) hc
    rw [sq]
    exact (Nat.div_lt_iff_lt_mul ha).mp (by omega)
  have ht := halfway hp h5 he hj hsmall
  exact ⟨ht,even_shift hodd h4 hk0 hc hce hsize,by rw [ht]; exact A211384Sharp.exponent_bound hj⟩

/-- Order test excluding all exponents, without computing any term after b. -/
theorem exclude {p b c h : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (he : p = 2*b+1)
    (hc : 0 < c) (hce : Even c)
    (hs : (A211384Research.envelope b b / a b * c+1)^(h+1) < a b-c)
    (ht : orderOf (2 : ZMod (a b-c)) ≤ (h+1)*(2*period (a b))) (j : ℕ) :
    a p ≠ 4^j := by
  intro hj
  obtain ⟨ht',hlt,_⟩ := earlier hp hb he hj hc hce hs
  rw [ht'] at ht
  exact hlt.not_ge ht

/-- In the geometric case the two radical periods themselves recover
both the stride s and the number m of summands. In particular the
preceding period must be a multiple of three times their difference. -/
theorem adjacent_periods {p b j r y k : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j) (hy : Odd y)
    (hr : a (b-1) = 2^r*y) (hk : a (p-1) = k*a b)
    (hl : k < y) (ht : orderOf (2 : ZMod y) = 2*j-r) :
    period (a b) = j ∧ 2 * period y = 2*j-r ∧
    r = 2*(period (a b)-period y) ∧
    3 * (period (a b)-period y) ∣ period y := by
  obtain ⟨s,m,hs,hm,hm3,hsj,hk4,_⟩ := exceptional_sum hp hb hb3 he hj hy hr hk hl ht
  obtain ⟨_,_,_,_,_,_,_,h⟩ := predecessor hp hb hb3 he hj hy hr hk
  have hrs : r = 2*s := by
    apply (Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)))
    change (2:ℕ)^r = 2^(2*s)
    rw [← (h hl).2 ht,hk4,pow_mul]; rfl
  have hpp := OMA.A211384.prime_increment p (by omega) hp
  have hbb := OMA.A211384.prime_increment b hb3 hb
  have hjs : 4*s ≤ j := by rw [hsj,mul_comm s]; exact Nat.mul_le_mul_right _ hm
  have hpl := (A211384Research.candidate hp (by omega) he hj).1
  have hj5 : 5 ≤ j := by
    by_contra! h'
    have h5 := Nat.pow_le_pow_right (by decide : 0 < 4) (show j ≤ 4 by omega)
    have hindex : p ≤ a p := A211384Sharp.increasing.id_le p
    rw [hj] at hindex
    omega
  have hn4 : 4 ≤ j-s := by omega
  have hv : 4^(j-s) = k*y+1 := by
    have hv' : 4^j = k*(2^r*y+1)+1 := by rw [← hj,hpp,hk,hbb,hr]
    have hev : 2^r = k+1 := ((h hl).2 ht).symm
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (4:ℕ)^s)
    rw [← pow_add,Nat.add_sub_of_le (by omega : s ≤ j),hv',← hk4,hev]
    ring
  have ge {x t : ℕ} (hx : k < x) (ht : 4^t = k*x+1) : 2^t ≤ x := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,mul_comm t,pow_mul,show (2:ℕ)^2 = 4 by decide,ht]
    nlinarith [Nat.mul_le_mul_right x (show k+1 ≤ x by omega)]
  have hx : k < a b := by
    rw [hbb,hr]
    have := Nat.le_mul_of_pos_left y (by positivity : 0 < (2:ℕ)^r)
    omega
  have ht' : 4^j = k*a b+1 := by rw [← hj,hpp,hk]
  have hper : period (a b) = j := full_period (by omega : 4 ≤ j)
    (by rw [ht',Nat.add_sub_cancel]; exact dvd_mul_left ..) (ge hx ht')
  have hyp : period y = j-s := full_period hn4
    (by rw [hv,Nat.add_sub_cancel]; exact dvd_mul_left ..) (ge hl hv)
  rw [hper,hyp,show j-(j-s)=s by omega]
  refine ⟨rfl,by omega,by omega,?_⟩
  obtain ⟨u,hu⟩ : 3 ∣ m-1 := by omega
  refine ⟨u,?_⟩
  rw [hsj,show m = 3*u+1 by omega,Nat.mul_add,mul_one,Nat.add_sub_cancel]
  ring

end A211384Intervals
