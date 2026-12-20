import A211384Track22FiniteSpanPackBoost

/-!
# Use a divisor of the base to locate the start of the chain
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b c : Nat}

theorem TieFlight.span_mul (h : TieFlight b k u) (d : Nat) :
    TieFlight (b*d) k (u*d) := by
  induction h with
  | start => exact .start
  | step _ hi ho hj ho' ih =>
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact .step ih hi ho hj ho'

theorem Peak.span_pack_uniform (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hw : TieFlight b k u) (hb : 0<b) (hr : 3≤r) (ho : ¬2∣r) (he : z=r*u)
    (hp : z≤q*b) (hk : 2+4*spanBoostCost z≤2^k)
    (hd : d≤2*(q*b)) (hl : 1<d) : Q 2 d≤Q 2 z^3 := by
  rcases le_or_gt q z with hq|hq
  · exact h.span_pack_limit hz hc hs hf hq hw hb hr ho he hp hk hd hl
  have hm := Nat.le_mul_of_pos_right (4*Nat.log 2 z-1)
    (by omega : 0<Nat.log 2 z+2)
  unfold spanBoostCost at hk
  exact h.tie_uniform hz hc hs hf hq hw hb hr ho he (by omega) hd hl

theorem Peak.span_pack_count (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hx : x∣z) (ho : ¬2∣x) (hq : x≤q)
    (hk : 2+4*spanBoostCost z≤2^k) (hw : 4*k+1≤x.primeFactorsList.length)
    (hd : d≤2*(q*(z/x))) (hl : 1<d) :
    Q 2 d≤Q 2 z^3 := by
  have hxp := Nat.pos_of_dvd_of_pos hx (by omega : 0<z)
  have hv (i : Nat) (hi : i∈x.primeFactorsList) : 3≤ i ∧ ¬2∣i := by
    have ht := Nat.prime_of_mem_primeFactorsList hi
    have hu := Nat.dvd_of_mem_primeFactorsList hi
    have hh : ¬2∣i := fun ha => ho (Nat.dvd_trans ha hu)
    have := ht.two_le
    exact ⟨by omega,hh⟩
  obtain ⟨b,u,r,ht,hb,hr,ho,he⟩ := tie_list_odd hv hw
    (by rw [Nat.prod_primeFactorsList hxp.ne']) hxp
  have hn := Nat.div_pos (Nat.le_of_dvd (by omega : 0<z) hx) hxp
  have h₀ : z=r*(u*(z/x)) := by rw [←Nat.mul_assoc,←he,Nat.mul_div_cancel' hx]
  have h₁ := Nat.mul_le_mul hq (Nat.le_mul_of_pos_left (z/x) hb)
  rw [Nat.mul_div_cancel' hx] at h₁
  exact h.span_pack_uniform hz hc hs hf (ht.span_mul (z/x)) (Nat.mul_pos hb hn)
    hr ho h₀ h₁ hk (Nat.le_trans hd (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hb)))) hl

end A211384Rounding
#print axioms A211384Rounding.TieFlight.span_mul
#print axioms A211384Rounding.Peak.span_pack_uniform
#print axioms A211384Rounding.Peak.span_pack_count
