import A211384SuperTripleDualTangent
import A211384SuperTripleDualCluster

/-!
# Prime gaps between two small doubling quotients

For example, if Q₂(x), Q₂(y) ≤ 6 and x≤y≤2x, the interval (x,y]
contains at most sixteen primes in the union of the classes
17 modulo 264 and 257 modulo 432.
-/
namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter Finset
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {b i j x y p q d C n K B : ℕ}

def Hit (C t : ℕ) : Prop :=
  t.Prime ∧ 3≤t ∧ C ≤ (a (2*(t-1))).gcd (a (2*t-1))

theorem hit_raises (hp : Hit C p) (h : Q 2 p ≤ C) : Q 2 (p-1)<Q 2 p := by
  obtain ⟨hp,ht,hg⟩ := hp
  have h₁ := increasing (show 2*(p-1)<2*p-1 by omega)
  have h₂ := increasing (show 2*p-1<2*p by omega)
  have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁)
    (Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..))
  by_contra! hj
  have h₄ := Nat.mul_le_mul_right (a (p-1)) hj
  rw [mul_Q 2 (p-1)] at h₄
  rw [←mul_Q,OMA.A211384.prime_increment _ ht hp,mul_add,mul_one] at h₂
  omega

theorem sparse (hx : 0<x) (hxy : x≤y) (hu : y≤2*x) (hc : Q 2 y*Q 2 x ≤ C)
    (S : Finset ℕ) (hs : ∀ p∈S, x<p ∧ p≤y ∧ Hit C p) :
    1947*(S.card+Q 2 x/3) < 1000*Q 2 y*Q 2 x := by
  apply count_limit hx hxy hu S
  intro p hp
  obtain ⟨hl,hh,ht⟩ := hs p hp
  refine ⟨hl,hh,ht.1,ht.2.1,hit_raises ht (le_trans ?_ hc)⟩
  apply Nat.le_of_mul_le_mul_right _ (apos ht.1.pos)
  rw [mul_Q,mul_assoc]
  apply le_trans (increasing.monotone (Nat.mul_le_mul_left 2 hh))
  rw [←mul_Q]
  exact Nat.mul_le_mul_left _ ((increasing.monotone hu).trans (by
    rw [←mul_Q]
    exact Nat.mul_le_mul_left _ (increasing.monotone hl.le)))

def Mark (t : ℕ) : Prop := t.Prime ∧ (t%264=17 ∨ t%432=257)

theorem marked (hp : Mark p) : Hit 36 p := by
  obtain ⟨hp,ht⟩ := hp
  refine ⟨hp,by omega,?_⟩
  rcases ht with hr|hr
  · have h₁ := (show 36∣a 16 by decide +kernel).trans (term_dvd (show 16∣2*(p-1) by omega))
    have h₂ := (show 36∣a 33 by decide +kernel).trans (term_dvd (show 33∣2*p-1 by omega))
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (apos (by omega))) (Nat.dvd_gcd h₁ h₂)
  have h₁ := (show 120∣a 32 by decide +kernel).trans (term_dvd (show 32∣2*(p-1) by omega))
  have h₂ := (show 120∣a 27 by decide +kernel).trans (term_dvd (show 27∣2*p-1 by omega))
  exact le_trans (by decide : 36≤120)
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (apos (by omega))) (Nat.dvd_gcd h₁ h₂))

theorem sixteen (hx : 0<x) (hxy : x≤y) (hu : y≤2*x)
    (hv : Q 2 x≤6) (hw : Q 2 y≤6)
    (S : Finset ℕ) (hs : ∀ p∈S, x<p ∧ p≤y ∧ Mark p) :
    S.card≤16 := by
  have hh := sparse hx hxy hu (C:=36) (Nat.mul_le_mul hw hv) S
    (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1,marked (hs p hp).2.2⟩)
  have h₀ := Nat.mul_le_mul_right (Q 2 x) hw
  rw [mul_assoc] at hh
  omega

theorem separation (hK : 0<K) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p q d : ℕ, n=p*q*d → 0<p → p≤q →
      Q 2 (p*d) ≤ 6 → Q 2 (q*d) ≤ 6 →
      (2*p<q ∧ B*a (2*(p*d)) < a (q*d)) ∨
      (q≤2*p ∧ K*(q-p)<p ∧
        ∀ S : Finset ℕ, (∀ t∈S, p*d<t ∧ t≤q*d ∧ Mark t) → S.card≤16) := by
  filter_upwards [near hK 6,far 6 B,eventually_gt_atTop 0] with n h₁ h₂ hn p q d he hp ho hv hw
  rcases lt_or_ge (2*p) q with h|h
  · exact .inl ⟨h,h₂ p q d he hp h hv hw⟩
  have hd := Nat.pos_of_mul_pos_left (show 0<p*q*d by omega)
  have hu : q*d≤2*(p*d) := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ h
  exact .inr ⟨h,h₁ p q d he hp ho h hv hw,
    sixteen (Nat.mul_pos hp hd) (Nat.mul_le_mul_right _ ho) hu hv hw⟩

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.sparse
#print axioms SuperGrowth.Triple.Dual.separation
