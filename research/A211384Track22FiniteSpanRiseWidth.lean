import A211384Track22FiniteSpanRiseFront
import A211384Track22FiniteRungBand

/-!
# The opposite prime requires an entire dense interval of larger prime factors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem Peak.span_rise_floor (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q+1) :
    a (z-1)^(2*(k+1))<14*12^k*Q q z := by
  have hv := slot_gcd h
  have h₁ : a (z-1)^2≤2*(Q 2 z*a (z-1)) := by
    rw [Nat.pow_two,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.pow_mul]
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left h₁ _)
  rw [Nat.mul_pow]
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (h.span_rise_endpoint hz hs hf hh hd hq)
    (Nat.two_pow_pos _))
  rw [show 12=6*2 by decide,Nat.mul_pow 6 2,Nat.pow_succ]
  exact Nat.le_of_eq (by ring)

theorem Peak.span_rise_width (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q+1)
    (hl : ∀ r∈z.primeFactors,q≤r) : RungPanel z q q (2*k+1) := by
  have hp := h.pair.right.large
  have hx : q^4≤z := by
    obtain ⟨i,j,f,g,hi,hj,hf',hg,h₁,h₂,h₃⟩ := (h.high_slot (by omega) hs hf hh).2.1
    have hi' := hl i (Nat.mem_primeFactors.mpr ⟨prime_iff.mp hi.prime,hi.dvd,by omega⟩)
    have he' := span_root_dvd (z:=z) (e:={i,j,f,g}) (by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption)
    have hb := Nat.le_of_dvd (by omega : 0<z) he'
    simp [spanRoot,show i≠j by omega,show i≠f by omega,show i≠g by omega,
      show j≠f by omega,show j≠g by omega,show f≠g by omega] at hb
    apply Nat.le_trans _ hb
    rw [show q^4=q*(q*(q*q)) by ring]
    exact Nat.mul_le_mul hi' (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  have hx' := Nat.le_trans (span_rise_threshold hq)
    (Nat.le_trans hx (by have := step_base_size (by omega : 26≤z);omega : z≤a (z-1)))
  by_contra! he
  let u := Nat.log q z+1
  have ht : rungRest q z u=∅ := by
    ext r
    simp only [rungRest,Finset.mem_filter,Finset.notMem_empty,iff_false]
    rintro ⟨hr,hr'⟩
    exact Nat.not_le_of_gt hr' (Nat.le_trans (Nat.le_of_dvd (by omega)
      (Nat.mem_primeFactors.mp hr).2.1) (Nat.lt_pow_succ_log_self (by omega : 1<q) z).le)
  have ha := (h.step_resets (by omega) (by omega) hs hf).2.2
  have hb := rung_rest_quot h.pair.right (by omega) ha (rung_front_paid q z u)
  rw [ht,Finset.prod_empty,Nat.mul_one] at hb
  have hr : ∀ r∈rungFront q z u,q<r := by
    intro r hr
    obtain ⟨hr,_,hn⟩ := Finset.mem_filter.mp hr
    have := hl r hr
    omega
  have hw := (rung_band_width he).inherit (m:=rungFront q z u)
    (fun r hh'=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh').1,hr _ hh'⟩)
  have hv := Nat.le_trans (Nat.le_of_dvd (rung_paid_pos (by omega)) hb)
    (span_rise_front (by omega) hz (by omega) hr hw)
  have hs' := h.span_rise_floor hz hs hf hh hd hq
  rw [show 2*(k+1)=2*k+1+1 by omega,Nat.pow_succ,Nat.mul_comm] at hs'
  exact Nat.not_lt_of_ge (Nat.mul_le_mul hx' hv) hs'

end A211384Rounding
#print axioms A211384Rounding.Peak.span_rise_floor
#print axioms A211384Rounding.Peak.span_rise_width
