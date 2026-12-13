import A211384BridgeShort
import Mathlib.Data.Nat.Dist

/-!
# A congruence sieve from earlier multiples of p

Write X = a(p), Y = a(p−1), V = XH+1 and a(p²−1) = YV.
Let M = a(d) for any d dividing p²−1 and take C = a(cp) = XE.
All prime divisors of M outside Y divide |H M − V E|, at most
H |M − C| + E. If the discrepancy vanishes then V divides M and
the quotient a(p²−1)/M divides Y. In that case every prime of the
predecessor outside Y is already present at d.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass A211384Research Filter Finset

set_option maxHeartbeats 1500000

def coeff (p c : ℕ) := a (c*p) / a p

theorem coeff_eq {p : ℕ} (_hp : 0 < p) (c : ℕ) :
    a (c*p) = a p * coeff p c := by
  unfold coeff
  exact (Nat.mul_div_cancel' (term_dvd (dvd_mul_left ..))).symm

def error (p H d c : ℕ) := Nat.dist (H*a d) ((a p*H+1)*coeff p c)

theorem error_le {p : ℕ} (hp : 0 < p) (H d c : ℕ) :
    error p H d c ≤ H*Nat.dist (a d) (a (c*p)) + coeff p c := by
  have h : (a p*H+1)*coeff p c = H*a (c*p) + coeff p c := by
    rw [coeff_eq hp c]
    ring
  rw [error,h]
  unfold Nat.dist
  rw [mul_add,Nat.mul_sub,Nat.mul_sub]
  omega

theorem error_zero {p H d c R : ℕ} (_hd : 0 < a d)
    (hB : a (p^2-1) = a (p-1)*(a p*H+1))
    (hR : a (p^2-1) = R*a d) (he : error p H d c = 0) :
    a p*H+1 ∣ a d ∧ R ∣ a (p-1) ∧ H ∣ coeff p c := by
  let V := a p*H+1
  have hv : 0 < V := Nat.succ_pos _
  have hc : V.Coprime H := by
    unfold V
    rw [Nat.coprime_mul_right_add_left]
    exact Nat.coprime_one_left _
  have hm : H*a d = V*coeff p c := Nat.eq_of_dist_eq_zero he
  have h₁ : V ∣ a d := hc.dvd_of_dvd_mul_left (by rw [hm]; exact dvd_mul_right ..)
  have h₂ : H ∣ coeff p c := hc.symm.dvd_of_dvd_mul_left (by rw [← hm]; exact dvd_mul_right ..)
  refine ⟨h₁,?_,h₂⟩
  obtain ⟨m,hm'⟩ := h₁
  apply Nat.dvd_of_mul_dvd_mul_right hv
  rw [← hB,hR,hm',mul_comm V,← mul_assoc,mul_right_comm R m V]
  exact dvd_mul_right ..

theorem mass_error {p H d S k : ℕ} (hs : 0 < S) (hY : a (p-1) ∣ S)
    (hB : a (p^2-1) = a (p-1)*(a p*H+1)) (hd : d ∣ p^2-1) (c : ℕ) :
    mass (a d) S k ∣ error p H d c := by
  apply mass_dvd
  intro r hr
  obtain ⟨hp,hv,hno,_⟩ := mem hs hr
  have h₀ := hv.trans (term_dvd hd)
  rw [hB] at h₀
  have h₁ := (hp.dvd_mul.mp h₀).resolve_left (fun h => hno (h.trans hY))
  have h₂ := dvd_mul_of_dvd_right hv H
  have h₃ := dvd_mul_of_dvd_left h₁ (coeff p c)
  exact dvd_add (Nat.dvd_sub h₂ h₃) (Nat.dvd_sub h₃ h₂)

def limit (p H d c : ℕ) := if error p H d c = 0 then a d else error p H d c

theorem slot_le {p H k q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hB : a (p^2-1) = a (p-1)*(a p*H+1)) (hq : q ∈ (p^2-1).primeFactors) (c : ℕ) :
    exactPart (p^2-1) (a p*a (p-1)) k q ≤ limit p H ((p^2-1)/q) c := by
  let S := a p*a (p-1)
  let N := p^2-1
  have hs : 0 < S := Nat.mul_pos (positive _ hp.pos) (positive _ (by omega))
  have ht := Nat.mul_pos hs (smaller_pos N q)
  have hu : a (p-1) ∣ S * smaller N q := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hv : N/q ∣ p^2-1 := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
  have hh : exactPart N S k q ∣ part N S k q := Nat.gcd_dvd_right ..
  unfold limit
  split
  · exact Nat.le_of_dvd (positive _ (quot_pos hq)) (hh.trans (mass_self ..))
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero (by assumption)) (hh.trans (mass_error ht hu hB hv c))

theorem product_bound :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let N := p^2-1
      let S := a p*a (p-1)
      ∃ H : ℕ, 1 < H ∧ a N = a (p-1)*(a p*H+1) ∧
        ∀ f : ℕ → ℕ, a (p^2) < (mass (a (p-1)*H+1) S 6 *
          (terminal N S 6 * ∏ q ∈ N.primeFactors, limit p H (N/q) (f q))) ^ 100 := by
  filter_upwards [eventual_mass,eventually_ge_atTop 3] with p hm hp3 hp hu N S
  obtain ⟨H,hH,ha,hb⟩ := A211384ABC.split_square hp hp3 hu
  obtain ⟨hs,h₀⟩ := hm hp hu
  have hh : 1 < H := by
    by_contra! h
    rw [show H=1 by omega,mul_one,← OMA.A211384.prime_increment _ hp3 hp,← sq] at ha
    exact hs.ne ha.symm
  refine ⟨H,hh,hb,?_⟩
  intro f
  rw [exact_maximal hp hp3 ha hu] at h₀
  apply h₀.trans_le
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact prod_le_prod (fun q hq => slot_le (k:=6) hp hp3 hb hq (f q))

def anchor (p q : ℕ) := if q ∣ p-1 then (p-1)/q else (p+1)/q

theorem divide_anchor {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q ∈ (p^2-1).primeFactors) :
    let N := p^2-1
    let c := anchor p q
    c ∣ N/q ∧ a c ∣ (a p * a (p-1)) * smaller N q := by
  intro N c
  obtain ⟨hprime,hdiv,hne⟩ := Nat.mem_primeFactors.mp hq
  have he : N = (p-1)*(p+1) := by
    unfold N
    rw [Nat.sub_mul,mul_add,mul_one,one_mul,sq]
    have : p ≤ p*p := Nat.le_mul_of_pos_left _ hp.pos
    omega
  by_cases h : q ∣ p-1
  · have hc : q*c = p-1 := by rw [show c=(p-1)/q by simp [c,anchor,h],Nat.mul_div_cancel' h]
    refine ⟨(Nat.dvd_div_iff_mul_dvd hdiv).mpr ?_,?_⟩
    · rw [hc]
      exact (show p-1 ∣ N by rw [he]; exact dvd_mul_right ..)
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (term_dvd (by rw [← hc]; exact dvd_mul_left ..)) _) _
  have ht : 2 ∣ p-1 := by
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
    omega
  have h₂ : 2 ∣ N := by rw [he]; exact dvd_mul_of_dvd_left ht _
  have h₂q : 2 < q := lt_of_le_of_ne hprime.two_le (by rintro rfl; contradiction)
  have hz : q ∣ p+1 := (hprime.dvd_mul.mp (show q ∣ (p-1)*(p+1) from he ▸ hdiv)).resolve_left h
  have hc : q*c = p+1 := by rw [show c=(p+1)/q by simp [c,anchor,h],Nat.mul_div_cancel' hz]
  refine ⟨(Nat.dvd_div_iff_mul_dvd hdiv).mpr ?_,?_⟩
  · rw [hc]
    exact (show p+1 ∣ N by rw [he]; exact dvd_mul_left ..)
  have h₂' : 2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h₂,hne⟩
  have h₁ : c ∣ N/2 := by
    rw [Nat.dvd_div_iff_mul_dvd h₂,he,← hc]
    exact Nat.mul_dvd_mul ht (dvd_mul_left ..)
  have hm : a (N/2) ∣ smaller N q :=
    Finset.dvd_lcm (f:=fun i => a (N/i)) (mem_filter.mpr ⟨h₂',h₂q⟩)
  exact dvd_mul_of_dvd_right ((term_dvd h₁).trans hm) _

theorem slot_error {p H k q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hB : a (p^2-1) = a (p-1)*(a p*H+1)) (hq : q ∈ (p^2-1).primeFactors) :
    let N := p^2-1
    let c := anchor p q
    let S := a p*a (p-1)
    a c * part N S k q ∣ error p H (N/q) c ∧ a c * part N S k q ∣ a (N/q) := by
  intro N c S
  have hs : 0 < S := Nat.mul_pos (positive _ hp.pos) (positive _ (by omega))
  have ht := Nat.mul_pos hs (smaller_pos N q)
  have hu : a (p-1) ∣ S * smaller N q := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hv : N/q ∣ p^2-1 := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨hc,h₁⟩ := divide_anchor hp hp3 hq
  have h₂ : a c ∣ a (N/q) := term_dvd hc
  have h₃ : (a c).Coprime (part N S k q) := by
    apply Nat.coprime_of_dvd
    intro r hr hd he
    exact (mem ht (light_of_dvd hr he)).2.2.1 (hd.trans h₁)
  have h₄ : (a c).Coprime (a p) := by
    apply Nat.coprime_of_dvd
    intro r hr hd he
    have h₅ := ((hd.trans h₂).trans (term_dvd hv)).trans (by rw [hB])
    have h₆ := dvd_mul_of_dvd_left he (a (p-1)*H+1)
    have h₇ : a p*(a (p-1)*H+1) = a (p-1)*(a p*H+1)+1 := by
      rw [OMA.A211384.prime_increment _ hp3 hp]
      ring
    rw [h₇] at h₆
    exact hr.not_dvd_one ((Nat.dvd_add_right h₅).mp h₆)
  have h₈ : a c ∣ coeff p c := h₄.dvd_of_dvd_mul_left
    (by rw [← coeff_eq hp.pos]; exact term_dvd (dvd_mul_right ..))
  have h₉ : a c ∣ error p H (N/q) c := by
    have hl := dvd_mul_of_dvd_right h₂ H
    have hr := dvd_mul_of_dvd_right h₈ (a p*H+1)
    exact dvd_add (Nat.dvd_sub hl hr) (Nat.dvd_sub hr hl)
  exact ⟨h₃.mul_dvd_of_dvd_of_dvd h₉ (mass_error ht hu hB hv c),
    h₃.mul_dvd_of_dvd_of_dvd h₂ (mass_self ..)⟩

def charge (p H q : ℕ) :=
  let c := anchor p q
  limit p H ((p^2-1)/q) c / a c

theorem charge_bound {p H q k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hB : a (p^2-1) = a (p-1)*(a p*H+1)) (hq : q ∈ (p^2-1).primeFactors) :
    exactPart (p^2-1) (a p*a (p-1)) k q ≤ charge p H q := by
  let N := p^2-1
  let c := anchor p q
  let S := a p * a (p-1)
  have h₁ : 0 < c := Nat.pos_of_dvd_of_pos (divide_anchor hp hp3 hq).1 (quot_pos hq)
  have h₂ : 0 < a c := positive _ h₁
  have h₃ : exactPart N S k q ≤ part N S k q :=
    Nat.le_of_dvd (mass_pos ..) (Nat.gcd_dvd_right ..)
  obtain ⟨h₄,h₅⟩ := slot_error (k:=k) hp hp3 hB hq
  apply h₃.trans
  apply (Nat.le_div_iff_mul_le h₂).mpr
  rw [mul_comm]
  unfold limit
  split
  · exact Nat.le_of_dvd (positive _ (quot_pos hq)) h₅
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (by assumption)) h₄

theorem charge_product :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let N := p^2-1
      let S := a p*a (p-1)
      ∃ H : ℕ, 1 < H ∧ a N = a (p-1)*(a p*H+1) ∧
        a (p^2) < (mass (a (p-1)*H+1) S 6 *
          (terminal N S 6 * ∏ q ∈ active N S 6, charge p H q)) ^ 100 := by
  filter_upwards [eventual_mass,eventually_ge_atTop 3] with p hm hp3 hp hu N S
  obtain ⟨H,hH,ha,hb⟩ := A211384ABC.split_square hp hp3 hu
  obtain ⟨hs,h₀⟩ := hm hp hu
  have hh : 1 < H := by
    by_contra! h
    rw [show H=1 by omega,mul_one,← OMA.A211384.prime_increment _ hp3 hp,← sq] at ha
    exact hs.ne ha.symm
  refine ⟨H,hh,hb,?_⟩
  rw [exact_maximal hp hp3 ha hu] at h₀
  change a (p^2) < (mass (a (p-1)*H+1) S 6 *
    (terminal N S 6 * ∏ q ∈ N.primeFactors, exactPart N S 6 q)) ^ 100 at h₀
  rw [active_prod] at h₀
  apply h₀.trans_le
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact prod_le_prod (fun q hq => charge_bound (k:=6) hp hp3 hb (mem_filter.mp hq).1)

end A211384Bridge
