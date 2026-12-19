import A211384Track22FourOddLast
import A211384Track22ThirdLarge

/-!
# A repeated factor excludes every sufficiently large odd product of four primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fo_supported_bound (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n p q r x, Prior n → IsPrime p → IsPrime q → IsPrime r →
      3≤p → p<q → q<r → (x=p ∨ x=q ∨ x=r) →
      w≤p*(q*(r*x)) → 2*(p*(q*(r*x)))<n → Q 2 (p*(q*(r*x)))≤b →
      c*modulus (p*(q*(r*x)))<a (p*(q*(r*x))) := by
  obtain ⟨l,hl⟩ := hg.fo_three_second b c
  obtain ⟨s,hs⟩ := hg.odd_small b c
  obtain ⟨v,hv⟩ := hg.fo_far_bound (b+c) l
  obtain ⟨u,hu⟩ := hg.third_large (b+c) (l*(l*l)+1)
  refine ⟨u+s+v*(v*(v*v))+1,?_⟩
  intro n p q r x h hp hq hr ho hi hj he ht hn hc
  apply Nat.lt_of_not_ge
  intro hm
  have h₁ : IsPrime x := by rcases he with rfl|rfl|rfl <;> assumption
  have hx := h₁.large
  have hf : FoSupported p q r x := by
    intro t h₀ hd
    have := h₀.large
    have := (h₁.factors _ hd).resolve_left (by omega)
    omega
  have hw := hl n p q r x h hp hq hr ho hi hj (by omega) hf hn hc hm
  have hb : 7≤p := by
    apply Nat.le_of_not_lt
    intro h₂
    have h₃ := odd_prime_not_even hp ho
    have hd : 3∣p*(q*(r*x)) ∨ 5∣p*(q*(r*x)) := by
      rcases (by omega : p=3 ∨ p=5) with he'|he' <;> subst p
      · exact .inl (Nat.dvd_mul_right ..)
      · exact .inr (Nat.dvd_mul_right ..)
    exact Nat.not_le_of_lt (hs n _ h (by omega) hn (fo_odd hp hq hr ho hi hj hf) hd hc) hm
  have hm' := Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega : c≤b+c))
  by_cases he' : x=r
  · subst x
    have h₂ := hv n p q r h hp hq hr hb hi (by omega) hj hn (by omega) hm'
    have := Nat.mul_le_mul (by omega : p≤v) (Nat.mul_le_mul (by omega : q≤v)
      (Nat.mul_le_mul (by omega : r≤v) (by omega : r≤v)))
    omega
  obtain ⟨d,t,hd,hd',h₂,h₃,h₄⟩ := hu n _ p q h (by omega) hn (by omega) hm' hp hq hi
    (Nat.dvd_mul_right ..) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _)
  have h₅ : d=r := by
    have hh := hd.large
    have ha : ¬d∣p := fun hl => h₂ ((hp.factors _ hl).resolve_left (by omega))
    have h₆ := fix_three_dvd hq hr h₁ hd ((hd.coprime_of_not_dvd ha).dvd_of_dvd_mul_left
      (by exact ⟨t,hd'⟩ : d∣p*(q*(r*x))))
    omega
  subst d
  have h₆ := Nat.mul_left_cancel (by omega : 0<r)
    (show r*(p*(q*x))=r*t by rw [←hd'];ac_rfl)
  have := Nat.mul_le_mul (by omega : p≤l) (Nat.mul_le_mul (by omega : q≤l) (by omega : x≤l))
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fo_supported_bound
