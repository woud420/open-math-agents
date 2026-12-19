import A211384Track22FourBoundScaledLast

/-!
# Four distinct odd primes with thirteen least and arbitrary multiplicities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem FourSupport.large (hf : FourSupport p q r s x)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hi : p<q) (hj : q<r) (hk : r<s) (hd : d∣p*(q*(r*(s*x)))) (hd' : IsPrime d) : d≤s := by
  have hl := hd'.large
  by_cases hp' : d∣p
  · have := hp.factors _ hp';omega
  have h₁ := (hd'.coprime_of_not_dvd hp').dvd_of_dvd_mul_left hd
  by_cases hq' : d∣q
  · have := hq.factors _ hq';omega
  have h₂ := (hd'.coprime_of_not_dvd hq').dvd_of_dvd_mul_left h₁
  by_cases hr' : d∣r
  · have := hr.factors _ hr';omega
  have h₃ := (hd'.coprime_of_not_dvd hr').dvd_of_dvd_mul_left h₂
  by_cases hs' : d∣s
  · have := hs.factors _ hs';omega
  have := hf d hd' ((hd'.coprime_of_not_dvd hs').dvd_of_dvd_mul_left h₃)
  omega

theorem AboveTwo.fb_scaled_bound (hg : AboveTwo) (hp : IsPrime p) (ho : 7≤p) (b c : Nat)
    (hv : ∃ w, ∀ n q r s x, FbScaled n (b+c) p q r s x → s<w) :
    ∃ w, ∀ n q r s x, OddBand n b (p*(q*(r*(s*x)))) →
      IsPrime q → IsPrime r → IsPrime s → p<q → q<r → r<s → FourSupport p q r s x →
      a (p*(q*(r*(s*x))))≤c*modulus (p*(q*(r*(s*x)))) → p*(q*(r*(s*x)))<w := by
  obtain ⟨u,hu⟩ := hv
  obtain ⟨v,hv⟩ := hg.triples.large_factor b u
  refine ⟨v,?_⟩
  intro n q r s x h hq hr hs hi hj hk hh hm
  apply Nat.lt_of_not_ge
  intro hw
  have h₀ : OddBand n (b+c) (p*(q*(r*(s*x)))) :=
    ⟨h.before,⟨h.low.1,h.low.2.1,Nat.le_trans h.low.2.2 (by omega)⟩,h.odd⟩
  have h₁ := hu n q r s x (h₀.fb_scaled hp hq hr hs ho hi hj hk hh
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega))))
  obtain ⟨d,hd,hd',hl⟩ := hv n _ h.before hw h.low.2.1 h.odd h.low.2.2
  have := hh.large hp hq hr hs hi hj hk hd' hd
  omega

theorem AboveTwo.four_list_thirteen (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n q r s x, OddBand n b (13*(q*(r*(s*x)))) →
      IsPrime q → IsPrime r → IsPrime s → 13<q → q<r → r<s → FourSupport 13 q r s x →
      a (13*(q*(r*(s*x))))≤c*modulus (13*(q*(r*(s*x)))) → 13*(q*(r*(s*x)))<w :=
  hg.fb_scaled_bound thirteenPrime (by decide) b c (hg.fb_scaled_last (b+c))

end A211384Rounding
#print axioms A211384Rounding.FourSupport.large
#print axioms A211384Rounding.AboveTwo.fb_scaled_bound
#print axioms A211384Rounding.AboveTwo.four_list_thirteen
