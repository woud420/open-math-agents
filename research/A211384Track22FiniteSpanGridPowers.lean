import A211384Track22FiniteSpanGridPaid

/-!
# A growing prime count without a multiplier bound
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem span_grid_q_power (hq : 4*2^k≤q) : 7*12^k≤q^4 := by
  have ha := Nat.pow_le_pow_left hq 4
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm k, Nat.pow_mul] at ha
  exact Nat.le_trans (Nat.mul_le_mul (by decide : 7≤4^4)
    (Nat.pow_le_pow_left (by decide : 12≤2^4) k)) ha

theorem Peak.span_grid_power_paid (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q)
    (hu : 0<u) (hb : RungEarly q z u b) (hp : 0<b)
    (hk : 0<k) (hl : q^4*b≤z) : RungPack z q u (2*k*u) :=
  h.span_grid_twice hz hs hf hh hd hq hu hb hp hk
    (Nat.le_trans (Nat.mul_le_mul_right _ (span_grid_q_power hq))
      (Nat.le_trans hl (by have := step_base_size (by omega : 26≤z);omega)))

theorem Peak.span_grid_above (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q)
    (hu : 0<u) (hk : 0<k) (hl : ∀ r∈z.primeFactors,r=q ∨ q^u<r) :
    RungPack z q u (2*k*u) := by
  have hw : RungEarly q z u 1 := fun r hr hv hn=>
    False.elim (Nat.not_lt_of_ge hv ((hl r hr).resolve_left hn))
  apply h.span_grid_power_paid hz hs hf hh hd hq hu hw (by decide) hk
  rw [Nat.mul_one]
  have hq' := h.pair.right.large
  have hu' := Nat.le_self_pow (by omega : u≠0) q
  obtain ⟨i,j,f,g,hi,hj,hf',hg,h₁,h₂,h₃⟩ := (h.high_slot (by omega) hs hf hh).2.1
  have hi' : q≤ i := by
    have hr := hl i (Nat.mem_primeFactors.mpr ⟨prime_iff.mp hi.prime,hi.dvd,by omega⟩)
    omega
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

end A211384Rounding
#print axioms A211384Rounding.span_grid_q_power
#print axioms A211384Rounding.Peak.span_grid_power_paid
#print axioms A211384Rounding.Peak.span_grid_above
