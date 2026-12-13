import A211384BridgeRatio

/-!
# A common missing factor across every vanishing discrepancy

For each exceptional q, both predecessor quotients lose the reduced
numerator H/gcd(H,L). Every divisor index carrying a full prime power
of Y from this numerator must contain the complete q-part of p²−1
for every exceptional q simultaneously.
-/

namespace A211384Bridge
open Filter Finset A211384LowMass A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2000

def numerator (H L : ℕ) := H/H.gcd L

def packet (p H : ℕ) :=
  ∏ q ∈ exceptional p H, q^((p^2-1).factorization q)

theorem large_numerator {H L : ℕ} (hL : 0 < L) (hH : L < H) :
    1 < numerator H L := by
  have hd := Nat.le_of_dvd hL (Nat.gcd_dvd_right H L)
  apply Nat.lt_of_mul_lt_mul_left (a:=H.gcd L)
  rw [mul_one,numerator,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  exact hd.trans_lt hH

theorem reduced_dvd {H L R : ℕ} (hH : 0 < H) (hd : H ∣ R*L) :
    numerator H L ∣ R := by
  have hg := Nat.gcd_pos_of_pos_left L hH
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),mul_comm L]
  exact hd

theorem common_missing {p H L q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hL : 0 < L) (hH : L < H) (hq : q ∈ exceptional p H)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1))
    (hc : a (p*(p-1)) = a (p-1)*(a p*L)) :
    let G := numerator H L
    G ∣ H ∧ 1 < G ∧ G*a ((p^2-1)/q) ∣ a (p^2-1) ∧
      G*a (anchor p q) ∣ a (p-1) ∧ G ∣ a (p-1) := by
  intro G
  obtain ⟨hq',he⟩ := mem_filter.mp hq
  obtain ⟨R,hR⟩ := term_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq'))
  rw [mul_comm _ R] at hR
  have hw := zero_wide hp hp3 hL hH hq' hR hb hc he
  have hv := zero_anchor hp (hL.trans hH) hq' hR hb he
  have h₀ : G ∣ R := reduced_dvd (hL.trans hH) hw.2.2.1
  have h₁ : anchor p q ∣ p-1 := by
    rw [show anchor p q = (p-1)/q by simp [anchor,hv.1]]
    exact Nat.div_dvd_of_dvd hv.1
  have h₂ : G*a (anchor p q) ∣ a (p-1) := by
    rw [mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd (term_dvd h₁)).mp (h₀.trans hv.2)
  refine ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..),large_numerator hL hH,?_,h₂,
    (dvd_mul_right ..).trans h₂⟩
  rw [hR]
  exact Nat.mul_dvd_mul h₀ dvd_rfl

theorem source_packet {N d r : ℕ} {s : Finset ℕ}
    (hN : N ≠ 0) (hd : d ∣ N) (hr : r.Prime)
    (hs : s ⊆ N.primeFactors) (hno : ∀ q ∈ s, r*a (N/q) ∣ a N)
    (ht : r^((a N).factorization r) ∣ a d) :
    (∏ q ∈ s, q^(N.factorization q)) ∣ d := by
  have hi := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hN)
  have hN' := (positive N (Nat.pos_of_ne_zero hN)).ne'
  obtain ⟨m,hm⟩ := hd
  have hm₀ : m ≠ 0 := by intro h; rw [h,mul_zero] at hm; exact hN hm
  have hq (q : ℕ) (hq : q ∈ s) : ¬q ∣ m := by
    intro h
    have h₀ : d ∣ N/q := by
      rw [Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_primeFactors (hs hq)),hm,mul_comm q]
      exact Nat.mul_dvd_mul dvd_rfl h
    apply Nat.pow_succ_factorization_not_dvd hN' hr
    rw [pow_succ']
    exact (Nat.mul_dvd_mul dvd_rfl (ht.trans (term_dvd h₀))).trans (hno q hq)
  have hsub : s ⊆ d.primeFactors := by
    intro q h
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp (hs h)
    rw [hm] at hdiv
    exact Nat.mem_primeFactors.mpr ⟨hpr,(hpr.dvd_mul.mp hdiv).resolve_right (hq q h),hi.ne'⟩
  have he : (∏ q ∈ s, q^(N.factorization q)) = ∏ q ∈ s, q^(d.factorization q) := by
    apply Finset.prod_congr rfl
    intro q h
    rw [hm,Nat.factorization_mul hi.ne' hm₀,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hq q h),add_zero]
  rw [he]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans
    (Nat.prod_primeFactors_pow_factorization hi.ne').symm.dvd

theorem exceptional_source {p H L r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hL : 0 < L) (hH : L < H)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1))
    (hc : a (p*(p-1)) = a (p-1)*(a p*L))
    (hr : r.Prime) (hd : r ∣ numerator H L) :
    ∀ d : ℕ, d ∣ p^2-1 → r^((a (p-1)).factorization r) ∣ a d → packet p H ∣ d := by
  have hN : p^2-1 ≠ 0 := by
    have h : p ≤ p^2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
    omega
  have hv : ¬r ∣ a p*H+1 := by
    intro h
    have h₀ : r ∣ a p*H := dvd_mul_of_dvd_right
      (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..))) _
    exact hr.not_dvd_one ((Nat.dvd_add_right h₀).mp h)
  intro d hdiv ht
  apply source_packet hN hdiv hr (s:=exceptional p H) (filter_subset ..)
  · intro q hq
    have hg := common_missing hp hp3 hL hH hq hb hc
    exact (Nat.mul_dvd_mul hd dvd_rfl).trans hg.2.2.1
  rw [hb,Nat.factorization_mul (positive _ (by omega : 0 < p-1)).ne' (Nat.succ_ne_zero _),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hv,add_zero]
  exact ht

end A211384Bridge

#print axioms A211384Bridge.exceptional_source
