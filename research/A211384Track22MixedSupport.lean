import A211384Track22MixedNear
import A211384Track22FourBoundScaledSevenLast

/-!
# Odd indices divisible by a small prime and supported on at most four primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def FourOrLess (y : Nat) := ∃ p q r s, FourSupport p q r s y

theorem FourOrLess.covers (h : FourOrLess y)
    (hp : Factor y p) (hq : Factor y q) (hr : Factor y r) (hs : Factor y t)
    (hi : p<q) (hj : q<r) (hk : r<t) : FourSupport p q r t y := by
  obtain ⟨u,v,x,z,h⟩ := h
  intro d hd he
  have := h d hd he
  have := h p hp.prime hp.dvd
  have := h q hq.prime hq.dvd
  have := h r hr.prime hr.dvd
  have := h t hs.prime hs.dvd
  omega

theorem AboveTwo.mixed_four (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → FourOrLess y →
      (7∣y ∨ 11∣y ∨ 13∣y) → c*modulus y<a y := by
  obtain ⟨u,hu⟩ := hg.odd_four_distinct b c
  obtain ⟨v,hv⟩ := hg.four_list_seven b c
  obtain ⟨i,hi⟩ := hg.mixed_eleven b c
  obtain ⟨j,hj⟩ := hg.four_list_thirteen b c
  refine ⟨u+v+i+j,?_⟩
  intro n y h hy he hd
  apply Nat.lt_of_not_ge
  intro hm
  obtain ⟨p,q,r,s,hp,hq,hr,hs,h₀,h₁,h₂,h₃,h₄⟩ :=
    hu n y h.before (by omega) h.low.2.1 h.odd h.low.2.2 hm
  have hf := he.covers hp hq hr hs h₁ h₂ h₃
  have h₅ : p≤13 := by
    rcases hd with hd|hd|hd
    · have := hf _ sevenPrime hd;omega
    · have := hf _ elevenPrime hd;omega
    · have := hf _ thirteenPrime hd;omega
  have h₆ := odd_prime_not_even hp.prime (by omega)
  have h₇ : p≠9 := fun he => by
    have := hp.prime.factors 3 (by rw [he];decide)
    omega
  have h₈ : p≠11 := fun he =>
    Nat.not_le_of_lt (hi n y h (by omega) (he ▸ hp.dvd)) hm
  obtain ⟨x,hx⟩ := h₄
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
  have ht : FourSupport p q r s x := fun d hd he =>
    hf _ hd (Nat.dvd_trans he (by rw [hx,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc];exact Nat.dvd_mul_left ..))
  subst y
  rcases (by omega : p=7 ∨ p=13) with rfl|rfl
  · have := hv n q r s x h hq.prime hr.prime hs.prime h₁ h₂ h₃ ht hm
    omega
  have := hj n q r s x h hq.prime hr.prime hs.prime h₁ h₂ h₃ ht hm
  omega

end A211384Rounding
#print axioms A211384Rounding.FourOrLess.covers
#print axioms A211384Rounding.AboveTwo.mixed_four
