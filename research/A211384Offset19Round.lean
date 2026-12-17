import A211384Offset19Mixed

/-!
# Rounding the lower bound to the common residue modulo twelve

The units modulo twelve are their own inverses. The first admissible
positive multiple of L above a threshold thus has an explicit formula.
The test requires no auxiliary congruence witness.
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
variable {d n k l m x y u v i j b c g h w r s T : ℕ}


variable {p q r P L H : ℕ}

/-- First positive multiple of L at or above H whose quotient
has residue rL modulo twelve. -/
def round12 (L r H : ℕ) :=
  let b := (H-1)/L
  L*(b+1+((r*L+11-b%12)%12))

private theorem self_inverse (h : x*y%12=1) : y%12=x%12 := by
  have table : ∀ i j : Fin 12, i.val*j.val%12=1 → j.val=i.val := by decide
  rw [Nat.mul_mod] at h
  exact table ⟨x%12,by omega⟩ ⟨y%12,by omega⟩ h

theorem round_le (h : Bad n) (hs : n%6=1)
    (hd : d*P=a n) (hr : d%12=r%12) (hl : L∣P) (hb : H≤P) :
    round12 L r H≤P := by
  obtain ⟨g,hg⟩ := hl
  have ht : 0<P := Nat.pos_of_mul_pos_left
    (show 0<d*P by rw [hd];exact pos _ (by have := h.1;omega))
  rw [hg] at ht
  have h₀ : 0<L := Nat.pos_of_mul_pos_right ht
  have h₁ : 12∣a (n-1) :=
    (by decide +kernel : 12∣a 6).trans (term_dvd (by omega))
  have h₂ : r*L*g%12=1 := by
    have ha : d*(L*g)%12=1 := by rw [←hg,hd,h.2.2.2.2];omega
    rw [mul_assoc,Nat.mul_mod,←hr,←Nat.mul_mod]
    exact ha
  have h₃ := self_inverse h₂
  have h₄ : (H-1)/L<g := by
    apply (Nat.div_lt_iff_lt_mul h₀).mpr
    rw [mul_comm]
    omega
  rw [hg]
  unfold round12
  exact Nat.mul_le_mul_left _ (by omega)

theorem rounded_transfer (h : Bad n) (hs : n%6=1)
    (hd : d*P=a n) (hr : d%12=r%12) (hl : L∣P)
    (hpu : n=p*u) (hqv : n=q*v)
    (hu : P=x*a u) (hv : P=y*a v)
    (hu₀ : 26≤u) (hu₁ : u+1<n) (hu₂ : ¬u.Prime)
    (hv₀ : 26≤v) (hv₁ : v+1<n) (hv₂ : ¬v.Prime)
    (hgap : x*hi u 5<round12 L r (y*lo v 5)) : Earlier n := by
  by_contra he
  have hb : y*lo v 5≤P := by
    rw [hv]
    exact Nat.mul_le_mul_left _ (bounds h he hs hqv hv₀ hv₁ hv₂).1
  have ht : P≤x*hi u 5 := by
    rw [hu]
    exact Nat.mul_le_mul_left _ (bounds h he hs hpu hu₀ hu₁ hu₂).2
  exact hgap.not_ge ((round_le h hs hd hr hl hb).trans ht)

theorem rounded_family (h : Bad n) (he : ¬Earlier n) (hs : n%6=1)
    (hd : d*P=a n) (hr : d%12=r%12)
    (S : Finset ℕ) (X Z : ℕ → ℕ)
    (heq : ∀ i ∈ S, P=X i*a i) (hz : ∀ i ∈ S, Z i∣a i)
    (hdiv : ∀ i ∈ S, i∣n) (hc : ∀ i ∈ S, ¬i.Prime)
    (hsize : ∀ i ∈ S, 26≤ i ∧ i+1<n) :
    ∀ u ∈ S, ∀ v ∈ S,
      round12 (S.lcm (fun i => X i*Z i)) r (X v*lo v 5)≤X u*hi u 5 := by
  intro u hu v hv
  have h₁ : n=(n/u)*u := (Nat.div_mul_cancel (hdiv u hu)).symm
  have h₂ : n=(n/v)*v := (Nat.div_mul_cancel (hdiv v hv)).symm
  obtain ⟨hu₀,hu₁⟩ := hsize u hu
  obtain ⟨hv₀,hv₁⟩ := hsize v hv
  exact le_of_not_gt fun hgap => he (rounded_transfer h hs hd hr
    (family_dvd S X Z heq hz) h₁ h₂ (heq u hu) (heq v hv)
    hu₀ hu₁ (hc u hu) hv₀ hv₁ (hc v hv) hgap)

end A211384Offset19
#print axioms A211384Offset19.round_le
#print axioms A211384Offset19.rounded_transfer
#print axioms A211384Offset19.rounded_family
