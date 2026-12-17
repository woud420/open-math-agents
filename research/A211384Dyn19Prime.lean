import A211384UniversalRange

/-!
# Three primes forcing growth above six

Each prime is one modulo eight and two modulo three. Thus both indices
2t−2 and 2t−1 have terms divisible by four. If the doubling quotient at
t is below six, it is three and the preceding one can be at most two.
-/
namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge
open A211384Universal.Budget
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n m t x y z : ℕ}

def Good (t : ℕ) : Prop := t.Prime ∧ t%8=1 ∧ t%3=2

def Supply (m : ℕ) : Prop := ∃ x y z, Good x ∧ Good y ∧ Good z ∧
    m<x ∧ x<y ∧ y<z ∧ 9*z<10*m

theorem gap (h : Good t) (hm : 3≤t) (hu : a (2*t)<6*a t) :
    a (2*t)=3*a t ∧ a (2*(t-1))≤2*a (t-1) := by
  have hc := prime_multiple h.1 hm
  have hd := mult_lower h.1.pos 2
  rw [mult_eq] at hu
  have := Nat.lt_of_mul_lt_mul_right hu
  have e : a (2*t)=3*a t := by rw [mult_eq,show mult 2 t=3 by omega]
  obtain ⟨ht,hr,hs⟩ := h
  have h₀ := OMA.A211384.prime_increment _ hm ht
  have h₁ := (by decide +kernel : 4∣a 16).trans (term_dvd (show 16∣2*(t-1) by omega))
  have h₂ := (by decide : 4∣a 3).trans (term_dvd (show 3∣2*t-1 by omega))
  have h₃ := increasing (show 2*(t-1)<2*t-1 by omega)
  have h₄ := increasing (show 2*t-1<2*t by omega)
  refine ⟨e,?_⟩
  rw [mult_eq]
  apply Nat.mul_le_mul_right
  by_contra! hx
  have hv := Nat.mul_le_mul_right (a (t-1)) hx
  rw [←mult_eq] at hv
  omega

theorem supply_growth (hm : 2≤ m) (hs : Supply m) (hn : 20*m≤9*n) :
    6*a m<a n := by
  obtain ⟨x,y,z,hx,hy,hz,h₁,h₂,h₃,h₄⟩ := hs
  by_contra! h
  have hg (t : ℕ) (h₀ : Good t) (hl : m<t) (hu : t≤z) :
      a (2*t)=3*a t ∧ a (2*(t-1))≤2*a (t-1) :=
    gap h₀ (by omega) (by have := increasing hl;have := increasing (show 2*t<n by omega);omega)
  obtain ⟨hx',_⟩ := hg x hx h₁ (by omega)
  obtain ⟨hy',hy''⟩ := hg y hy (by omega) h₃.le
  obtain ⟨hz',hz''⟩ := hg z hz (by omega) le_rfl
  have := increasing h₁
  have := increasing (show y-1<y by omega)
  have := increasing (show z-1<z by omega)
  have := increasing.monotone (show 2*x≤2*(y-1) by omega)
  have := increasing.monotone (show 2*y≤2*(z-1) by omega)
  have := increasing (show 2*z<n by omega)
  omega

def check (x : Item) : Bool :=
  decide ((value x)%8=1 ∧ (value x)%3=2) && A211384Universal.Proth.check x.1 x.2

theorem sound {x : Item} (h : check x=true) : Good (value x) := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨A211384Universal.Proth.certified h.2,h.1⟩

abbrev Row := Item × Item × Item

def certify : ℕ → ℕ → List Row → Bool
  | lo,hi,[] => decide (hi≤lo)
  | lo,hi,(x,y,z)::rs =>
    check x && check y && check z && decide (value x<value y ∧ value y<value z ∧
      9*value z<10*lo) && certify (value x) hi rs

theorem rows {lo hi : ℕ} {rs : List Row} (hs : certify lo hi rs=true)
    (hl : lo≤ m) (hu : m<hi) : Supply m := by
  induction rs generalizing lo with
  | nil => rw [certify,decide_eq_true_eq] at hs;omega
  | cons r rs ih =>
    obtain ⟨x,y,z⟩ := r
    simp only [certify,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨hx,hy⟩,hz⟩,h₁,h₂,h₃⟩,hr⟩ := hs
    rcases le_or_gt (value x) m with h|h
    · exact ih hr h
    exact ⟨_,_,_,sound hx,sound hy,sound hz,h,h₁,h₂,by omega⟩

end A211384Dyn19
#print axioms A211384Dyn19.rows
#print axioms A211384Dyn19.supply_growth
