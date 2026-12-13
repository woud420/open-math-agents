import A211384WidePrimeDistance

/-!
# A large simple-prime contribution at an individual late divisor

Every d>pR dividing n<p² has a different complementary divisor
below p/R. In particular, the number of candidates for a first
appearance is bounded by the number of small divisors. If that
number is at most L, one candidate contributes simple-prime mass
strictly above A^(1/(4L)).
-/

namespace A211384Wide
open A211384ABC Filter Finset A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2100000

def credited (n R d : ℕ) :=
  (light (a n) (earlyCost n R) 1).filter fun r => r∣a d ∧ ¬r∣before n d

def firstMass (n R d : ℕ) := ∏ r∈credited n R d, r

theorem credited_facts {n R d r : ℕ} (hs : d∈n.divisors) (hd : 3≤d)
    (hr : r∈credited n R d) :
    r.Prime ∧ r∣round d ∧ ¬r∣before n d ∧
    ¬r∣earlyCost n R ∧ (a n).factorization r=1 ∧ (round d).factorization r=1 := by
  obtain ⟨hr,h₀,h₁⟩ := mem_filter.mp hr
  obtain ⟨hp,h₂,h₃,h₄⟩ := A211384LowMass.mem (early_pos ..) hr
  have hn := pos n (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hs).2)
  have h₅ : r∣round d := by
    rw [recurrence d hd] at h₀
    exact (hp.dvd_mul.mp h₀).resolve_right
      (fun h => h₁ (h.trans (A211384LowMass.earlier hs)))
  have h₆ := (A211384LowMass.round_dvd hd).trans (term_dvd (Nat.mem_divisors.mp hs).1)
  have h₇ : 0<round d := Nat.succ_pos _
  have h₈ := (Nat.factorization_le_iff_dvd h₇.ne' hn.ne').mpr h₆
  exact ⟨hp,h₅,h₁,h₃,le_antisymm h₄ (hp.factorization_pos_of_dvd hn.ne' h₂),
    le_antisymm ((h₈ r).trans h₄) (hp.factorization_pos_of_dvd h₇.ne' h₅)⟩

theorem credited_factor {n R : ℕ} (hn : 0<n) :
    lateCharge n R = ∏ d∈n.divisors.filter (R<·), firstMass n R d := by
  let S := n.divisors.filter (R<·)
  have h₀ : light (a n) (earlyCost n R) 1 = S.biUnion (credited n R) := by
    ext r
    constructor
    · intro hr
      obtain ⟨hp,hd,he,_⟩ := A211384LowMass.mem (early_pos ..) hr
      obtain ⟨d,hd',h₁,h₂,_⟩ := least_source hp hn hd
      have h₃ : R<d := by
        by_contra! h
        have hd₀ := (Nat.mem_divisors.mp hd').1
        have hd₁ : d∈early n R :=
          mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hd₀ hn,h⟩,hd₀⟩
        exact he (h₁.trans (dvd_prod_of_mem a hd₁))
      exact mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd',h₃⟩,mem_filter.mpr ⟨hr,h₁,h₂⟩⟩
    intro hr
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp hr
    exact (mem_filter.mp hd).1
  have h₁ : (↑S : Set ℕ).PairwiseDisjoint (credited n R) := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro r hr hr'
    obtain ⟨_,h₂,h₃⟩ := mem_filter.mp hr
    obtain ⟨_,h₄,h₅⟩ := mem_filter.mp hr'
    rcases lt_or_gt_of_ne hne with h|h
    · exact h₅ (h₂.trans (Finset.dvd_lcm (f:=a) (mem_filter.mpr ⟨(mem_filter.mp hi).1,h⟩)))
    exact h₃ (h₄.trans (Finset.dvd_lcm (f:=a) (mem_filter.mpr ⟨(mem_filter.mp hj).1,h⟩)))
  unfold lateCharge mass
  rw [h₀]
  exact Finset.prod_biUnion h₁

theorem first_pos (n R d : ℕ) : 0<firstMass n R d :=
  prod_pos fun _ hr =>
    (A211384LowMass.mem (early_pos ..) (mem_filter.mp hr).1).1.pos

def lateIndices (n p R : ℕ) := n.divisors.filter (p*R<·)

theorem late_card {p R n : ℕ} (hR : 1≤R) (hn : n<p^2) :
    #(lateIndices n p R)≤#(early n p) := by
  let f := fun d => n/d
  have h₀ (d : ℕ) (hd : d∈lateIndices n p R) : d*f d=n ∧ 0< f d ∧ R*f d<p := by
    obtain ⟨hd,h₁⟩ := mem_filter.mp hd
    obtain ⟨h₂,h₃⟩ := Nat.mem_divisors.mp hd
    have h₄ : d*f d=n := Nat.mul_div_cancel' h₂
    have h₅ : 0<f d := Nat.pos_of_mul_pos_left (by omega : 0<d*f d)
    refine ⟨h₄,h₅,?_⟩
    have h₆ := Nat.mul_lt_mul_of_pos_right h₁ h₅
    rw [mul_assoc,h₄] at h₆
    rw [sq] at hn
    exact Nat.lt_of_mul_lt_mul_left (h₆.trans hn)
  have h₁ : Set.InjOn f ↑(lateIndices n p R) := by
    intro d hd e he h
    obtain ⟨hd',h₀',_⟩ := h₀ d hd
    have he' := (h₀ e he).1
    rw [←h] at he'
    exact Nat.eq_of_mul_eq_mul_right h₀' (hd'.trans he'.symm)
  rw [←card_image_of_injOn h₁]
  apply card_le_card
  intro i hi
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
  obtain ⟨hd',hpos,h₀'⟩ := h₀ d hd
  have h₂ : f d≤p := (Nat.le_mul_of_pos_left _ hR).trans h₀'.le
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,h₂⟩,⟨d,by rw [mul_comm,hd']⟩⟩

theorem peak {p R n A J : ℕ} (hp : 2≤p) (hR : 1≤R) (hn : 0<n)
    (hn' : n<p^2) (hJ : #(early n p)≤J)
    (hc : A<lateCharge n (p*R)^4) (hA : 1≤A) :
    ∃ d∈n.divisors, p*R<d ∧ A<firstMass n (p*R) d^(4*J) := by
  let S := lateIndices n p R
  have h₀ : lateCharge n (p*R) ∣ ∏ d∈S, firstMass n (p*R) d :=
    (credited_factor hn).dvd
  have h₁ : #(lateIndices n p R)≤J := (late_card hR hn').trans hJ
  have h₂ : ∃ d∈S, A<firstMass n (p*R) d^(4*J) := by
    by_contra! h
    have h₃ := Finset.prod_le_prod (s:=S) (f:=fun d => firstMass n (p*R) d ^ (4*J))
      (g:=fun _ => A) h
    rw [prod_const,Finset.prod_pow,pow_mul] at h₃
    have h₄ : 0<J := by
      have h₅ := card_pos.mpr (show (early n p).Nonempty from
        ⟨1,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,by omega⟩,one_dvd _⟩⟩)
      omega
    have h₅ := Nat.le_of_dvd (show 0<∏ d∈S,firstMass n (p*R) d from prod_pos fun _ _ => first_pos ..) h₀
    have h₆ := Nat.pow_lt_pow_left (hc.trans_le (Nat.pow_le_pow_left h₅ _)) h₄.ne'
    exact h₆.not_ge (h₃.trans (Nat.pow_le_pow_right hA h₁))
  obtain ⟨d,hd,h⟩ := h₂
  exact ⟨d,(mem_filter.mp hd).1,(mem_filter.mp hd).2,h⟩

#print axioms peak
end A211384Wide
