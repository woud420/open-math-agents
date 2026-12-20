import A211384Track22FiniteSpanRiseAll

/-!
# Cold primes before the first nontrivial factor give a square logarithm bound
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem span_rise_exponent (hq : 4*2^k≤q+1) (hu : 0<u)
    (hl : q^(u*(2*((k+1)*u)+1))≤z) :
    2^(2*((k+1)*u)^2) < z := by
  have h₁ : 2^(k+1)<q := by rw [Nat.pow_succ];have := Nat.two_pow_pos k;omega
  have h₂ : (k+1)*(u*(2*((k+1)*u)+1))=2*((k+1)*u)^2+(k+1)*u := by ring
  have h₃ := Nat.pow_lt_pow_left h₁ (by positivity : u*(2*((k+1)*u)+1)≠0)
  rw [←Nat.pow_mul,h₂] at h₃
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right ..)) h₃) hl

theorem Peak.span_rise_ratio (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q+1)
    (hu : 0<u) (hl : ∀ r∈z.primeFactors,r=q ∨ q^u<r)
    (hw : 3≤u) :
    2^(2*((k+1)*u)^2)<z ∧
      RungPack z q u (2*((k+1)*u)) ∧ 2*((k+1)*u)<z.primeFactors.card := by
  have hp := (h.high_slot (by omega) hs hf hh).2.1
  obtain ⟨i,j,f,g,hi,hj,hf',hg,h₁,h₂,h₃⟩ := hp
  have hv (d : Nat) (hd : Factor z d) (hu : d≠q) : q^u<d :=
    (hl d (Nat.mem_primeFactors.mpr ⟨prime_iff.mp hd.prime,hd.dvd,by omega⟩)).resolve_left hu
  have h₄ : q^3≤j := by
    have h₅ := Nat.pow_le_pow_right (Nat.zero_lt_of_lt h.pair.right.large) hw
    by_cases hh : i=q
    · have := hv j hj (by omega)
      omega
    have := hv i hi hh
    omega
  have h₅ := span_root_dvd (z:=z) (e:={j,f,g}) (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> assumption)
  have h₆ := Nat.le_of_dvd (by omega : 0<z) h₅
  simp [spanRoot,show j≠f by omega,show j≠g by omega,show f≠g by omega] at h₆
  have h₇ : (14*12^k)^2≤z := by
    have h₈ : 14*12^k≤q^4 := by
      have hh : 3*2^k≤q := by have := Nat.two_pow_pos k;omega
      have h₀ := Nat.pow_le_pow_left hh 4
      rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm k, Nat.pow_mul] at h₀
      exact Nat.le_trans (Nat.mul_le_mul (by decide : 14≤3^4)
        (Nat.pow_le_pow_left (by decide : 12≤2^4) _)) h₀
    have := Nat.pow_le_pow_right (Nat.zero_lt_of_lt h.pair.right.large) (by decide : 2≤3)
    exact Nat.le_trans (Nat.pow_le_pow_left h₈ 2) (Nat.le_trans
      (Nat.le_of_eq (by ring : (q^4)^2=q^3*(q^3*q^2)))
      (Nat.le_trans (Nat.mul_le_mul h₄ (Nat.mul_le_mul (by omega) (by omega))) h₆))
  have ha : RungEarly q z u 1 := fun r hr hv hn=>
    False.elim (Nat.not_lt_of_ge hv ((hl r hr).resolve_left hn))
  have hb := Nat.le_sqrt.mpr (by rw [←Nat.pow_two];exact h₇ :
    14*12^k*(14*12^k)≤z)
  have hc := Nat.le_sqrt.mpr (by omega : 2*2≤z)
  have hh' := h.span_rise_count hz hs hf hh hd hq hu ha (by decide)
    (by rw [Nat.mul_one];exact Nat.le_trans hb (above (by omega)).le)
  have h₉ := A211384Rounding.span_grid_density (by omega) h.pair.right.large hh'
  exact ⟨span_rise_exponent hq hu h₉.1,hh',h₉.2⟩

end A211384Rounding
#print axioms A211384Rounding.span_rise_exponent
#print axioms A211384Rounding.Peak.span_rise_ratio
