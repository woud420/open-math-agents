import A211384Track22BoundedPart
import A211384Track22RectCost
import A211384Track22EvenLowReset
import A211384Track22FourOddDistinct
import A211384Track22JointTailOdd
import A211384Super

/-!
# Tripling growth from the standalone Lean 4.36.0 proof
-/
namespace A211384Rounding

theorem super_terms_eq (s : ℕ) : terms s=OMA.S_oeis_a211384.terms s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [terms,OMA.S_oeis_a211384.terms,ih]

theorem super_a_eq (n : ℕ) : a n=OMA.S_oeis_a211384.a n := by
  rw [a,OMA.S_oeis_a211384.a,super_terms_eq]

theorem triple_growth : TripleGrowth := by
  intro b
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.1
    (SuperGrowth.above_two b 3 1 (by decide) (by decide))
  refine ⟨t,?_⟩
  intro y hy
  have hh := ht y hy (3*y) (by omega)
  rw [←super_a_eq,←super_a_eq,←quot 3 y] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem eventual_three_factors {t b : ℕ} (ht : 2≤t) (hk : 11≤b) :
    ∃ w, ∀ n x, Prior n → Lower n 2 t b → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, x-4<y ∧ y≤x ∧ Q 2 y=b ∧ b<Q 2 (y-1) ∧
        a y≤b*modulus y ∧ ∃ p q r, 1<p ∧ 1<q ∧ 1<r ∧ y=p*(q*r) :=
  triple_growth.triple ht hk

theorem eventual_square_class (b : ℕ) :
    ∃ t, ∀ n x p, Prior n → t≤p → IsPrime p → ¬2∣x → p^2∣x →
      2*x<n → Q 2 x≤b → p%192=127 :=
  triple_growth.square_sixtyfour b

theorem eventual_power_bound (b : ℕ) :
    ∃ t, ∀ n x p k, Prior n → IsPrime p → 3≤k → ¬2∣x → p^k∣x →
      2*x<n → Q 2 x≤b → p^k<t :=
  triple_growth.power_bound b

theorem above_two : AboveTwo := by
  intro b u v hv hu
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.1 (SuperGrowth.above_two b u v hv hu)
  refine ⟨t,?_⟩
  intro x y hx hy
  rw [super_a_eq,super_a_eq]
  exact ht x hx y hy

theorem eventual_near_distinct (b : ℕ) :
    ∃ t, ∀ n x, Prior n → t≤x → 2*x<n → Q 2 x≤b →
      ∃ y, x-4<y ∧ y≤x ∧ Q 2 y≤b ∧ b<Q 2 (y-1) ∧ a y≤b*modulus y ∧
        ThreeDistinct y :=
  above_two.near_distinct b

theorem eventual_successor (b c : ℕ) :
    ∃ t, ∀ n x p, Prior n → t≤p → IsPrime p → ¬2∣x → p^2∣x →
      2*x<n → Q 2 x≤b →
      p%192=127 ∧ Q 2 (2*(p+1))≤b ∧ Q 2 (6*(p+1))≤b ∧
      c*a (2*p+1)<a (2*(p+1)) ∧ a (2*(p+1))=modulus (2*(p+1)) ∧
      ∃ r s, IsPrime r ∧ IsPrime s ∧ r≠2 ∧ s≠2 ∧ r≠s ∧ r∣p+1 ∧ s∣p+1 :=
  above_two.successor b c

theorem eventual_three_qr (b : ℕ) :
    ∃ w, ∀ n q r, Prior n → IsPrime q → IsPrime r → 5≤q → q<r →
      2*(3*(q*r))<n → Q 2 (3*(q*r))≤b →
      a (3*(q*r))≤b*modulus (3*(q*r)) → r<w :=
  above_two.no_large_three b

theorem eventual_five_qr (b : ℕ) :
    ∃ w, ∀ n q r, Prior n → IsPrime q → IsPrime r → 7≤q → q<r →
      2*(5*(q*r))<n → Q 2 (5*(q*r))≤b →
      a (5*(q*r))≤b*modulus (5*(q*r)) → r<w :=
  above_two.no_large_five b

theorem eventual_odd_triple_bound (b c : ℕ) :
    ∃ w, ∀ n y, Prior n → w≤y → 2*y<n → ¬2∣y → 3∣y → Q 2 y≤b →
      c*modulus y<a y :=
  above_two.odd_triple_bound b c

theorem eventual_odd_predecessor (b : ℕ) :
    ∃ w, ∀ n y, Prior n → w≤y → 2*y<n → ¬2∣y → 3∣y → Q 2 y≤b →
      Q 2 (y-1)≤Q 2 y :=
  above_two.odd_predecessor b

theorem eventual_near_restricted (b : ℕ) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, x-4<y ∧ y≤x ∧ Q 2 y≤b ∧ b<Q 2 (y-1) ∧ a y≤b*modulus y ∧
        ThreeDistinct y ∧ (2∣y ∨ ¬3∣y) :=
  above_two.near_restricted b

theorem eventual_odd_small (b c : ℕ) :
    ∃ w, ∀ n y, Prior n → w≤y → 2*y<n → ¬2∣y → (3∣y ∨ 5∣y) → Q 2 y≤b →
      c*modulus y<a y :=
  above_two.odd_small b c

theorem eventual_odd_small_back (b : ℕ) :
    ∃ w, ∀ n y, Prior n → w≤y → 2*y<n → ¬2∣y → (3∣y ∨ 5∣y) → Q 2 y≤b →
      Q 2 (y-1)≤Q 2 y :=
  above_two.odd_small_back b

theorem eventual_small_classes (b : ℕ) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → ¬2∣x → Q 2 x≤b →
      (3∣x → ¬5∣x ∧ ¬5∣x-1) ∧
      (5∣x → x%3=2 ∧ ¬7∣x ∧ ¬7∣x-1 ∧ ¬9∣x-1) :=
  above_two.small_classes b

theorem eventual_five_divisors (b : ℕ) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*(5*x)<n → ¬2∣x → Q 2 (5*x)≤b →
      ∀ d, d∣x → d%3=1 :=
  above_two.five_divisors b

theorem eventual_no_large_seven (b : ℕ) :
    ∃ w, ∀ n q r, Prior n → IsPrime q → IsPrime r → 7<q → q<r →
      2*(7*(q*r))<n → Q 2 (7*(q*r))≤b →
      a (7*(q*r))≤b*modulus (7*(q*r)) → r<w :=
  above_two.no_large_seven b

theorem eventual_odd_finite (k : ℕ) :
    ∃ w, ∀ p q z, Prior (p*q*z) → 3≤p → p≤q → 1<z → z≤k →
      Q p (q*z)≤Q p z → p*q*z<w :=
  triple_growth.odd_finite k

theorem eventual_three_large (b t : ℕ) :
    ∃ w, ∀ n y, Prior n → w≤y → 2*y<n → Q 2 y≤b → a y≤b*modulus y →
      ThreeLarge y t :=
  above_two.three_large b t

theorem eventual_shared (b t : ℕ) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b → Shared n t b :=
  above_two.shared b t

theorem eventual_reduce_drop (k t : ℕ) :
    ∃ w, ∀ n, ¬Prior n →
      ∃ p q z, Peak p q z ∧ p≤q ∧ p*q*z<n ∧
        (p*q*z<w ∨ k<z ∨ (p=2 ∧ Shared (p*q*z) t (a (2*k)))) :=
  above_two.reduce_drop k t

theorem eventual_thirty_nine (b : ℕ) :
    ∃ t, ∀ n x l, OddBand n b x → LargeFactors x t l → l.length≤39 :=
  above_two.thirty_nine b

theorem eventual_short_part (b : ℕ) :
    ∃ t w, ∀ n x, OddBand n b x → ShortPart x t w :=
  above_two.short_part b

theorem bounded_odd_factors (b : ℕ) :
    ∃ w, ∀ n x, Prior n → 1<x → 2*x<n → ¬2∣x → Q 2 x≤b →
      ∃ l : List ℕ, (∀ p∈l, IsPrime p) ∧ l.prod=x ∧ l.length≤w := by
  obtain ⟨_,w,hw⟩ := eventual_short_part b
  exact ⟨w+39,fun n x h hx hn ho hc =>
    (hw n x ⟨h,⟨hx,hn,hc⟩,ho⟩).bound (by omega)⟩

theorem eventual_tri_bound (b c : ℕ) :
    ∃ w, ∀ n p q r, Prior n → IsPrime p → IsPrime q → IsPrime r → p<q → q<r →
      2*(p*(q*r))<n → Q 2 (p*(q*r))≤b → a (p*(q*r))≤c*modulus (p*(q*r)) → p<w :=
  above_two.tri_bound b c

theorem eventual_tri_predecessor (b : ℕ) :
    ∃ w, ∀ n p q r, Prior n → IsPrime p → IsPrime q → IsPrime r → w≤p →
      p<q → q<r → 2*(p*(q*r))<n → Q 2 (p*(q*r))≤b →
      Q 2 (p*(q*r)-1)≤Q 2 (p*(q*r)) :=
  above_two.tri_predecessor b

theorem eventual_rect_floor (b : ℕ) :
    ∃ w, ∀ n y, RectBefore n → w≤y → 2*y<n → b<Q 2 y :=
  triple_growth.rect_floor b

theorem eventual_fix_small (b c k : ℕ) :
    ∃ w, ∀ n p q r, Prior n → IsPrime p → IsPrime q → IsPrime r →
      11≤p → p<q → q<r → q≤k →
      2*(p*(q*r))<n → Q 2 (p*(q*r))≤b → a (p*(q*r))≤c*modulus (p*(q*r)) → r<w :=
  above_two.fix_small b c k

theorem eventual_no_large_eleven (b c : ℕ) :
    ∃ w, ∀ n q r, Prior n → IsPrime q → IsPrime r → 11<q → q<r →
      2*(11*(q*r))<n → Q 2 (11*(q*r))≤b →
      a (11*(q*r))≤c*modulus (11*(q*r)) → r<w :=
  above_two.no_large_eleven b c

theorem eventual_no_large_thirteen (b c : ℕ) :
    ∃ w, ∀ n q r, Prior n → IsPrime q → IsPrime r → 13<q → q<r →
      2*(13*(q*r))<n → Q 2 (13*(q*r))≤b →
      a (13*(q*r))≤c*modulus (13*(q*r)) → r<w :=
  above_two.no_large_thirteen b c

theorem eventual_no_large_seventeen (b c : ℕ) :
    ∃ w, ∀ n q r, Prior n → IsPrime q → IsPrime r → 17<q → q<r →
      2*(17*(q*r))<n → Q 2 (17*(q*r))≤b →
      a (17*(q*r))≤c*modulus (17*(q*r)) → r<w :=
  above_two.no_large_seventeen b c

theorem eventual_odd_pqr_bound (b c : ℕ) :
    ∃ w, ∀ n p q r, Prior n → IsPrime p → IsPrime q → IsPrime r →
      3≤p → 3≤q → 3≤r → w≤p*(q*r) → 2*(p*(q*r))<n →
      Q 2 (p*(q*r))≤b → c*modulus (p*(q*r))<a (p*(q*r)) :=
  above_two.odd_pqr_bound b c

theorem eventual_odd_pqr_predecessor (b : ℕ) :
    ∃ w, ∀ n p q r, Prior n → IsPrime p → IsPrime q → IsPrime r →
      3≤p → 3≤q → 3≤r → w≤p*(q*r) → 2*(p*(q*r))<n →
      Q 2 (p*(q*r))≤b → Q 2 (p*(q*r)-1)≤Q 2 (p*(q*r)) :=
  above_two.odd_pqr_predecessor b

theorem eventual_even_low_reset (b c d : ℕ) :
    ∃ w, ∀ n p q, Prior n → IsPrime p → IsPrime q → 3≤p → p<q → w≤q →
      2*(2*(p*q))<n → Q 2 (2*(p*q))≤b → a (2*(p*q))≤c*modulus (2*(p*q)) →
      q%3=1 ∧ q%5≠3 ∧ OddReset b d (2*q-1) :=
  above_two.even_low_reset b c d

theorem eventual_four_odd_least (b c : ℕ) :
    ∃ w, ∀ n p q r s, Prior n → IsPrime p → IsPrime q → IsPrime r → IsPrime s →
      p<q → q<r → r<s → 2*(p*(q*(r*s)))<n → Q 2 (p*(q*(r*s)))≤b →
      a (p*(q*(r*s)))≤c*modulus (p*(q*(r*s))) → p<w :=
  above_two.four_odd_least b c

theorem eventual_three_support_least (b c : ℕ) :
    ∃ w, ∀ n p q r x, Prior n → IsPrime p → IsPrime q → IsPrime r →
      p<q → q<r → 0<x → FoSupported p q r x → 2*(p*(q*(r*x)))<n →
      Q 2 (p*(q*(r*x)))≤b → a (p*(q*(r*x)))≤c*modulus (p*(q*(r*x))) → p<w :=
  above_two.fo_three_least b c

theorem bounded_peak_nonsparse (k : ℕ) :
    ∃ w, ∀ p q z, Peak p q z → z≤k → ¬JointSparse z → p*q*z<w :=
  triple_growth.joint_family k

theorem bounded_peak_fifteen (k : ℕ) :
    ∃ w, ∀ p q z, Peak p q z → z≤k → 15∣z → p*q*z<w :=
  triple_growth.joint_fifteen k

theorem bounded_peak_odd_reset (k : ℕ) :
    ∃ w, ∀ p q z, Peak p q z → p≤q → 3≤z → z≤k → ¬2∣z → (3∣z ∨ 5∣z) →
      share p q z (a (z-1)+2) → (test p q z).fits (proposal a z 1 z) → p*q*z<w :=
  above_two.joint_odd_reset k

theorem bounded_binary_odd_endpoint (b c : ℕ) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → ¬2∣q*z → (3∣q*z ∨ 5∣q*z) →
      a (q*z)≤c*modulus (q*z) → q*z<w :=
  above_two.joint_odd b c

theorem eventual_odd_four_distinct (b c : ℕ) :
    ∃ w, ∀ n y, Prior n → w≤y → 2*y<n → ¬2∣y → Q 2 y≤b → a y≤c*modulus y →
      ∃ p q r s, Factor y p ∧ Factor y q ∧ Factor y r ∧ Factor y s ∧
        7≤p ∧ p<q ∧ q<r ∧ r<s ∧ p*(q*(r*s))∣y :=
  above_two.odd_four_distinct b c

end A211384Rounding
#print axioms A211384Rounding.triple_growth
#print axioms A211384Rounding.eventual_three_factors
#print axioms A211384Rounding.eventual_square_class
#print axioms A211384Rounding.eventual_power_bound
#print axioms A211384Rounding.above_two
#print axioms A211384Rounding.eventual_near_distinct
#print axioms A211384Rounding.eventual_successor
#print axioms A211384Rounding.eventual_three_qr
#print axioms A211384Rounding.eventual_five_qr
#print axioms A211384Rounding.eventual_odd_triple_bound
#print axioms A211384Rounding.eventual_odd_predecessor
#print axioms A211384Rounding.eventual_near_restricted
#print axioms A211384Rounding.eventual_odd_small
#print axioms A211384Rounding.eventual_odd_small_back
#print axioms A211384Rounding.eventual_small_classes
#print axioms A211384Rounding.eventual_five_divisors
#print axioms A211384Rounding.eventual_no_large_seven
#print axioms A211384Rounding.eventual_odd_finite
#print axioms A211384Rounding.eventual_three_large
#print axioms A211384Rounding.eventual_shared
#print axioms A211384Rounding.eventual_reduce_drop
#print axioms A211384Rounding.eventual_thirty_nine
#print axioms A211384Rounding.eventual_short_part
#print axioms A211384Rounding.bounded_odd_factors
#print axioms A211384Rounding.eventual_tri_bound
#print axioms A211384Rounding.eventual_tri_predecessor
#print axioms A211384Rounding.eventual_rect_floor
#print axioms A211384Rounding.eventual_no_large_eleven
#print axioms A211384Rounding.eventual_fix_small
#print axioms A211384Rounding.eventual_no_large_thirteen
#print axioms A211384Rounding.eventual_no_large_seventeen
#print axioms A211384Rounding.eventual_odd_pqr_bound
#print axioms A211384Rounding.eventual_odd_pqr_predecessor
#print axioms A211384Rounding.eventual_even_low_reset
#print axioms A211384Rounding.eventual_four_odd_least
#print axioms A211384Rounding.eventual_three_support_least
#print axioms A211384Rounding.bounded_peak_nonsparse
#print axioms A211384Rounding.bounded_peak_fifteen
#print axioms A211384Rounding.bounded_peak_odd_reset
#print axioms A211384Rounding.bounded_binary_odd_endpoint
#print axioms A211384Rounding.eventual_odd_four_distinct
