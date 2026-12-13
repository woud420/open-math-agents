import A211384CompositeFactors

/-!
# The fourth-power alternative for sequences

For mixed products p q with p−1 | q−1 and q ≤ Qp, Q^1601 ≤ q, or
for prime powers of exponent at least three, suppose the step is a unit
and little of the prime support outside X Y occurs with multiplicity
at most three. Then A=XU, B=YV with nearly fourth-power quotients.
If both are squares the mixed case has just two possibilities for a(q).
The smaller one requires q=2p−1.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2000

variable {n p q k : ℕ}

def Fourth (A B X Y : ℕ) : Prop :=
  A^99 < X^300 ∧
  ∃ i j u v : ℕ, 0 < i ∧ 0 < j ∧ 0 < u ∧ 0 < v ∧
    A=X*(i^4*u) ∧ B=Y*(j^4*v) ∧ (u*v)^40 < X

def SquareQuotients (A B X Y : ℕ) : Prop :=
  ∃ u v : ℕ, A=X*u^2 ∧ B=Y*v^2

theorem at_unit (hp : p.Prime) (hp₃ : 3≤p)
    (hd : p∣n) (hd' : p-1∣n-1) (hu : a n=a (n-1)+1)
    (hs : (a p)^3≤a n)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L (a p))
    (hm : mass (a n*a (n-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a n) :
    Fourth (a n) (a (n-1)) (a p) (a (p-1)) ∧
    (SquareQuotients (a n) (a (n-1)) (a p) (a (p-1)) →
      a n=a p*(4*a (p-1)+1)^2 ∧ a (n-1)=a (p-1)*(4*a (p-1)+3)^2) := by
  have hx := OMA.A211384.prime_increment p hp₃ hp
  have hy := pos (p-1) (by omega)
  have ht' := ht.trans (lmono (pos _ hp.pos) (increasing.monotone
    (Nat.le_of_dvd (show 0<n by
      by_contra! h
      have := pow_pos (pos _ hp.pos) 3
      rw [show n=0 by omega,show a 0=0 by decide] at hs
      omega) hd)))
  obtain ⟨U,hU⟩ := term_dvd hd
  obtain ⟨V,hV⟩ := term_dvd hd'
  obtain ⟨h₀,_,i,j,u,v,hi,hj,hu',hv,h₁,h₂,h₃⟩ :=
    fourth_case hx hy hU hV hu hs ht' hm
  constructor
  · exact ⟨h₀,i,j,u,v,hi,hj,hu',hv,by rw [hU,h₁],by rw [hV,h₂],h₃⟩
  rintro ⟨r,s,hr,hs'⟩
  obtain ⟨rfl,rfl⟩ := (light_square hx hy hr hs' hu hs ht).resolve_left hm.not_gt
  exact ⟨hr,hs'⟩

theorem eventual_unit :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n : ℕ, p∣n → p-1∣n-1 →
      a n=a (n-1)+1 → (a p)^3≤a n →
      mass (a n*a (n-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a n →
      Fourth (a n) (a (n-1)) (a p) (a (p-1)) ∧
      (SquareQuotients (a n) (a (n-1)) (a p) (a (p-1)) →
        a n=a p*(4*a (p-1)+1)^2 ∧ a (n-1)=a (p-1)*(4*a (p-1)+3)^2) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 3,
    h.eventually (eventually_ge_atTop (heightThreshold (1/1000) : ℝ))]
    with p hp₃ ht hp n hd hd' hu hs hm
  exact at_unit hp hp₃ hd hd' hu hs
    (ht.trans (lmono hp.pos (increasing.id_le p))) hm

theorem cubes_only :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ k : ℕ, 3≤k →
      a (p^k)=a (p^k-1)+1 →
      mass (a (p^k)*a (p^k-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a (p^k) →
      k=3 ∧ Fourth (a (p^3)) (a (p^3-1)) (a p) (a (p-1)) ∧
      (SquareQuotients (a (p^3)) (a (p^3-1)) (a p) (a (p-1)) →
        a (p^3)=a p*(4*a (p-1)+1)^2 ∧ a (p^3-1)=a (p-1)*(4*a (p-1)+3)^2) := by
  filter_upwards [eventual_unit,eventually_ge_atTop 3] with p hw hp₃ hp k hk hu hm
  have hs := power_lower hp hp₃ hu
  have h := hw hp _ (dvd_pow_self p (by omega : k≠0))
    (by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd k))
    hu ((Nat.pow_le_pow_right (pos _ hp.pos) hk).trans hs) hm
  have h₁ := Nat.pow_le_pow_left hs 99
  rw [←pow_mul] at h₁
  have h₂ := h₁.trans_lt h.1.1
  have h₃ := (Nat.pow_lt_pow_iff_right (show 1 < a p from hp.one_lt.trans_le
    (increasing.id_le p))).mp h₂
  have : k=3 := by omega
  exact ⟨this,this ▸ h⟩

theorem mixed_options :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ Q q : ℕ, 0<Q → Q^1601 ≤ q →
      p<q → q.Prime → q≤Q*p → p-1∣q-1 →
      a (p*q) = a (p*q-1)+1 →
      mass (a (p*q)*a (p*q-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a (p*q) →
      Fourth (a (p*q)) (a (p*q-1)) (a p) (a (p-1)) ∧
      (SquareQuotients (a (p*q)) (a (p*q-1)) (a p) (a (p-1)) →
        (q=2*p-1 ∧ a q=4*a (p-1)+1) ∨ a q=a p*(4*a (p-1)+1)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp mixed_shifted
  obtain ⟨M,hM⟩ := eventually_atTop.mp (SuperGrowth.above_two 4 3 1 (by decide) (by decide))
  filter_upwards [eventual_unit,eventually_ge_atTop (N+M+20001)]
    with p hw hp' hp Q q hQ hQ' hpq hq hqp hd hu hm
  have hp₃ : 3≤p := by omega
  have hq₃ : 3≤q := by omega
  have hx := OMA.A211384.prime_increment p hp₃ hp
  have hz := OMA.A211384.prime_increment q hq₃ hq
  have hY : 20000≤a (p-1) := (show 20000≤p-1 by omega).trans (increasing.id_le _)
  have h₁ := hN q (by omega) Q p hQ hQ' hp hp₃ hpq.le hq hqp hd hu
  have h₂ := (Nat.mul_lt_mul_of_pos_right (by omega : a p<2*a p-1)
    (pos _ hq.pos)).trans_le h₁
  have h₃ : p-1∣p*q-1 := by
    rw [show p*q-1=(p-1)*q+(q-1) by
      rw [Nat.sub_mul,one_mul]
      have := Nat.le_mul_of_pos_left q hp.pos
      omega]
    exact dvd_add (dvd_mul_right ..) hd
  have h₄ := at_mixed hp hp₃ hq hpq (dvd_refl _) hd hu h₂ (by
    rw [one_pow];exact pos _ hp.pos : 1^2≤a p)
  rw [←hx,←pow_succ'] at h₄
  obtain ⟨h₅,h₆⟩ := hw hp _ (dvd_mul_right ..) h₃ hu h₄ hm
  refine ⟨h₅,fun h => ?_⟩
  have h₇ : 3∣a (p-1) := by
    have hod := hp.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at hod
    exact (show 3=a 2 by decide) ▸ term_dvd (show 2∣p-1 by omega)
  have h₈ : a (p-1) ∣ a q-1 := by rw [hz,Nat.add_sub_cancel];exact term_dvd hd
  rcases pell_factors hY h₇ hx (increasing hpq) h₈ (h₆ h).1
    (excess hp hp₃ hq hq₃ (dvd_refl _) hd hu) h₂ with h|h
  · left
    refine ⟨?_,h⟩
    have h₉ := hM (p-1) (by omega) (q-1)
    obtain ⟨t,ht⟩ := hd
    have : t=2 := by
      rcases lt_trichotomy t 2 with hl|he|hg
      · have := Nat.mul_le_mul_left (p-1) (show t≤1 by omega)
        omega
      · exact he
      have h₁₀ := Nat.mul_le_mul_left (p-1) hg
      have h₁₁ := h₉ (by omega)
      omega
    rw [this] at ht
    omega
  exact Or.inr h

end A211384Composite

#print axioms A211384Composite.mixed_options
#print axioms A211384Composite.cubes_only
