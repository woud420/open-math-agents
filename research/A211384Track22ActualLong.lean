import A211384Track22ActualShort
import A211384Track22ActualGreedy
import Mathlib.Data.Nat.Find

/-!
# A low ratio beyond both factors and the last earlier high ratio
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- Start at exponent i, end at the last high power k, and put the
    later low ratio at j. The comparison at k+1 carries a power of it. -/
structure Passage (b c i l r k j : ℕ) : Prop where
  starts : i ≤ k
  left : k ≤ l
  separated : l ≤ r
  right : r < j
  limit : j < l+r
  high : R b j < R b k
  price : R b j^(k-1) < c*a (b^(k+1))

theorem last_high (hi : 2 ≤ i) (hl : i ≤ l)
    (hx : x < b^(l+1)) (h : u^(l-1) < c*a x)
    (hv : c*a (b^i) ≤ R b i^(i-2)) :
    ∃ k, i ≤ k ∧ k ≤ l ∧ u < R b k ∧ u^(k-1) < c*a (b^(k+1)) := by
  have he : ∃ k, i ≤ k ∧ k ≤ l ∧ u < R b k := by
    by_cases hh : u < R b i
    · exact ⟨i,le_rfl,hl,hh⟩
    exact find_high hi hl hx h (hv.trans (Nat.pow_le_pow_left (by omega) _))
  obtain ⟨t,ht,ht',h₀⟩ := he
  let f := fun j => u < R b j
  let k := Nat.findGreatest f l
  have hm : f k := Nat.findGreatest_spec ht' (show f t from h₀)
  have hk : k ≤ l := Nat.findGreatest_le _
  have ht'' : t ≤ k := Nat.le_of_not_lt fun hh =>
    Nat.findGreatest_is_greatest (P:=f) hh ht' h₀
  refine ⟨k,by omega,hk,hm,?_⟩
  have ha := upper_run b (k+1) (l-k) u fun j hj hh =>
    Nat.le_of_not_lt (Nat.findGreatest_is_greatest (P:=f)
      (by omega : k < j) (by omega))
  rw [show k+1+(l-k)=l+1 by omega] at ha
  have hu := h.trans_le (Nat.mul_le_mul_left c ((term_mono hx.le).trans ha))
  rw [Nat.mul_left_comm,show l-1=l-k+(k-1) by omega,Nat.pow_add] at hu
  exact Nat.lt_of_mul_lt_mul_left hu

theorem passage (hb : 1 < b) (hi : 2 ≤ i) (hx : b^i ≤ x)
    (hy : x ≤ y) (hv : c*a (b^i) ≤ R b i^(i-2)) (hs : a (x*y) ≤ c*a x*a y) :
    ∃ k j, Passage b c i (Nat.log b x) (Nat.log b y) k j ∧ b^(j+1) ≤ x*y := by
  obtain ⟨hl,h₁,h₂⟩ := power_window hb hx
  obtain ⟨hr,h₃,h₄⟩ := power_window hb (h₁.trans hy)
  obtain ⟨j,hj,hj',hu⟩ := low_power hb (show 2 ≤ Nat.log b x by omega) h₁ h₃ h₄ hs
  obtain ⟨k,hk,hk',he,ha⟩ := last_high hi hl h₂ hu hv
  refine ⟨k,j,⟨hk,hk',hr,hj,hj',he,ha⟩,?_⟩
  have ht := Nat.pow_le_pow_right (show 0 < b by omega) (show j+1 ≤ Nat.log b x+Nat.log b y by omega)
  rw [Nat.pow_add b (Nat.log b x)] at ht
  exact ht.trans (Nat.mul_le_mul h₁ h₃)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.last_high
#print axioms A211384Rounding.LastFall.passage
