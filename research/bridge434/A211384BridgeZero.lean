import A211384BridgeDiscrepancy

/-!
# When the normalized discrepancy vanishes

Only q dividing p−1 can give equality. All fresh factors of the
predecessor then occur in a((p²−1)/q). A wide interval requires
a nontrivial common factor of H with the quotient of the predecessor
by that earlier term, excluding q = 2 and the case H coprime to Y.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass A211384Research A211384Prefix Finset

set_option maxHeartbeats 1600000

theorem zero_shape {p H d c R : ℕ} (hp : 0 < p) (hH : 0 < H)
    (hd : 0 < d) (hR : a (p^2-1) = R*a d)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) (he : error p H d c = 0) :
    c*p < d ∧ coeff p c = H*(a d - a (c*p)) ∧
    R*(a d - a (c*p)) = a (p-1) := by
  have h₀ : H*a d = (a p*H+1)*coeff p c := Nat.eq_of_dist_eq_zero he
  have h₁ : H*a d = H*a (c*p) + coeff p c := by
    rw [h₀,coeff_eq hp]
    ring
  have h₂ : 0 < coeff p c := Nat.pos_of_mul_pos_left
    (show 0 < (a p*H+1)*coeff p c by rw [← h₀]; exact Nat.mul_pos hH (positive _ hd))
  have h₃ : a (c*p) < a d := Nat.lt_of_mul_lt_mul_left (by rw [h₁]; omega : H*a (c*p) < H*a d)
  have h₄ : coeff p c = H*(a d - a (c*p)) := by rw [Nat.mul_sub,h₁]; omega
  have h₅ : a d = (a p*H+1)*(a d - a (c*p)) := by
    apply Nat.eq_of_mul_eq_mul_left hH
    rw [h₀,h₄,mul_left_comm]
  refine ⟨increasing.lt_iff_lt.mp h₃,h₄,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (a p*H))
  rw [← hb,hR,mul_assoc,mul_comm (a d - a (c*p)),← h₅]

theorem zero_anchor {p H q R : ℕ} (hp : p.Prime) (hH : 0 < H)
    (hq : q ∈ (p^2-1).primeFactors)
    (hR : a (p^2-1) = R*a ((p^2-1)/q))
    (hb : a (p^2-1) = a (p-1)*(a p*H+1))
    (he : error p H ((p^2-1)/q) (anchor p q) = 0) :
    q ∣ p-1 ∧ R ∣ a (p-1) / a (anchor p q) := by
  let c := anchor p q
  let d := (p^2-1)/q
  have hd : 0 < d := quot_pos hq
  obtain ⟨h₀,h₁,h₂⟩ := zero_shape hp.pos hH hd hR hb he
  have hq' : q ∣ p-1 := by
    have hn : p^2-1 = (p-1)*(p+1) := by
      rw [Nat.sub_mul,mul_add,mul_one,one_mul,sq]
      have := Nat.le_mul_of_pos_left p hp.pos
      omega
    obtain ⟨hprime,hdiv,hne⟩ := Nat.mem_primeFactors.mp hq
    by_contra h
    have hz : q ∣ p+1 := (hprime.dvd_mul.mp (hn ▸ hdiv)).resolve_left h
    have h₃ : q*c = p+1 := by rw [show c=(p+1)/q by simp [c,anchor,h],Nat.mul_div_cancel' hz]
    have h₄ : d = c*(p-1) := by
      apply Nat.eq_of_mul_eq_mul_left hprime.pos
      rw [show q*d=p^2-1 from Nat.mul_div_cancel' hdiv,hn,← h₃]
      ring
    exact h₀.not_ge (h₄.le.trans (Nat.mul_le_mul_left c (Nat.sub_le ..)))
  refine ⟨hq',?_⟩
  have hc : c ∣ d := (divide_anchor hp (by
    have := hp.two_le
    by_contra! h
    rw [show p=2 by omega] at hq'
    exact (Nat.prime_of_mem_primeFactors hq).not_dvd_one hq') hq).1
  have hc' := Nat.pos_of_dvd_of_pos hc hd
  have h₃ : a c ∣ a d - a (c*p) := Nat.dvd_sub (term_dvd hc) (term_dvd (dvd_mul_right ..))
  obtain ⟨j,hj⟩ := h₃
  change R*(a d - a (c*p)) = a (p-1) at h₂
  rw [← h₂,hj,mul_left_comm R,Nat.mul_div_cancel_left _ (positive _ hc')]
  exact dvd_mul_right ..

theorem zero_wide {p H L q R : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hL : 0 < L) (hH : L < H)
    (hq : q ∈ (p^2-1).primeFactors)
    (hR : a (p^2-1) = R*a ((p^2-1)/q))
    (hb : a (p^2-1) = a (p-1)*(a p*H+1))
    (hc : a (p*(p-1)) = a (p-1)*(a p*L))
    (he : error p H ((p^2-1)/q) (anchor p q) = 0) :
    q ∣ p-1 ∧ 2 < q ∧ H ∣ R*L ∧ ¬ H.Coprime R ∧ ¬ H.Coprime (a (p-1)) := by
  let c := anchor p q
  let d := (p^2-1)/q
  obtain ⟨h₀,_,h₂⟩ := zero_shape hp.pos (hL.trans hH) (quot_pos hq) hR hb he
  have h₃ := zero_anchor hp (hL.trans hH) hq hR hb he
  have h₄ : c ∣ p-1 := by
    rw [show c=(p-1)/q by simp [c,anchor,h₃.1]]
    exact Nat.div_dvd_of_dvd h₃.1
  have h₅ : a (c*p) ∣ a (p*(p-1)) := term_dvd (by
    rw [mul_comm c]; exact Nat.mul_dvd_mul dvd_rfl h₄)
  have hh := zero_shape hp.pos (hL.trans hH) (quot_pos hq) hR hb he
  let t := a d - a (c*p)
  have ht : 0 < t := Nat.sub_pos_of_lt (increasing h₀)
  have hv : H ∣ R*L := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (positive _ hp.pos) ht)
    have h₆ : a (c*p) = a p*t*H := by rw [coeff_eq hp.pos,hh.2.1]; unfold t c d; ring
    have h₇ : a (p*(p-1)) = a p*t*(R*L) := by rw [hc,← h₂]; unfold t c d; ring
    rwa [← h₆,← h₇]
  have hno : ¬ H.Coprime R := fun h => hH.not_ge (Nat.le_of_dvd hL (h.dvd_of_dvd_mul_left hv))
  have hR' : R ∣ a (p-1) := by rw [← h₂]; exact dvd_mul_right ..
  refine ⟨h₃.1,?_,hv,hno,fun h => hno (h.of_dvd_right hR')⟩
  apply lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hq).two_le
  intro h
  have hplus : q ∣ p+1 := by
    rw [← h]
    obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hyp : p-1 ∣ d := by
    rw [show d=(p^2-1)/q from rfl,Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_primeFactors hq)]
    rw [mul_comm]
    have hn : p^2-1 = (p-1)*(p+1) := by
      rw [Nat.sub_mul,mul_add,mul_one,one_mul,sq]
      have := Nat.le_mul_of_pos_left p hp.pos
      omega
    rw [hn]
    exact Nat.mul_dvd_mul dvd_rfl hplus
  obtain ⟨m,hm⟩ := term_dvd hyp
  have hd : R ∣ a p*H+1 := by
    apply Nat.dvd_of_mul_dvd_mul_left (positive (p-1) (by omega))
    rw [← hb,hR,hm,mul_left_comm R,← mul_assoc]
    exact dvd_mul_right ..
  apply hno
  apply Nat.Coprime.of_dvd_right hd
  rw [Nat.coprime_mul_right_add_right]
  exact Nat.coprime_one_right _

theorem zero_support {p H q R k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q ∈ (p^2-1).primeFactors)
    (hR : a (p^2-1) = R*a ((p^2-1)/q))
    (hb : a (p^2-1) = a (p-1)*(a p*H+1))
    (he : error p H ((p^2-1)/q) (anchor p q) = 0) :
    let N := p^2-1
    let S := a p*a (p-1)
    mass (a N) S k ∣ a (N/q) ∧ last N S k = 1 ∧
      ∀ j ∈ active N S k, j ≤ q := by
  intro N S
  have hs : 0 < S := Nat.mul_pos (positive _ hp.pos) (positive _ (by omega))
  have hv := (error_zero (positive _ (quot_pos hq)) hb hR he).1
  have hm : mass (a N) S k ∣ a (N/q) := by
    apply mass_dvd
    intro r hr
    obtain ⟨hr',hd,ho,_⟩ := mem hs hr
    rw [hb] at hd
    exact ((hr'.dvd_mul.mp hd).resolve_left (fun h => ho (dvd_mul_of_dvd_right h _))).trans hv
  obtain ⟨hprime,hdiv,hne⟩ := Nat.mem_primeFactors.mp hq
  have hd : a (N/q) ∣ modulus N := Finset.dvd_lcm (Nat.mem_properDivisors.mpr
    ⟨Nat.div_dvd_of_dvd hdiv,Nat.div_lt_self (by omega) hprime.one_lt⟩)
  refine ⟨hm,?_,?_⟩
  · have ht : 0 < modulus N := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
      fun _ h => (positive _ (Nat.pos_of_mem_properDivisors h)).ne')
    apply Nat.eq_one_of_dvd_one
    apply mass_dvd
    intro r hr
    obtain ⟨hr',hd',ho,_⟩ := mem (Nat.mul_pos hs ht) hr
    have hN : 3 ≤ N := by
      unfold N
      have : 9 ≤ p^2 := by nlinarith
      omega
    have h := hd'.trans (round_dvd hN)
    rw [hb] at h
    have h₁ := (hr'.dvd_mul.mp h).resolve_left
      (fun h' => ho (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h' _) _))
    exact (ho (dvd_mul_of_dvd_right ((h₁.trans hv).trans hd) _)).elim
  intro j hj
  by_contra! hj'
  obtain ⟨r,hr,hv⟩ := Nat.exists_prime_and_dvd (mem_filter.mp hj).2.ne'
  have h₁ : r ∣ mass (a N) S k := hv.trans (Nat.gcd_dvd_left ..)
  have h₂ : r ∣ part N S k j := hv.trans (Nat.gcd_dvd_right ..)
  have h₃ : a (N/q) ∣ smaller N j :=
    Finset.dvd_lcm (f:=fun i => a (N/i)) (mem_filter.mpr ⟨hq,hj'⟩)
  have h₄ := (mem (Nat.mul_pos hs (smaller_pos N j)) (light_of_dvd hr h₂)).2.2.1
  exact h₄ (dvd_mul_of_dvd_right ((h₁.trans hm).trans h₃) _)

end A211384Bridge

#print axioms A211384Bridge.charge_product
#print axioms A211384Bridge.zero_wide
#print axioms A211384Bridge.zero_support
