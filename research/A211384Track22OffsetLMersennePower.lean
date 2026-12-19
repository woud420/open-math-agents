import A211384Track22OffsetLMersennePrime

/-!
# Restrictions on the binary exponent of any low index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem two_power_not_three (k : Nat) : ¬ThreeDistinct (2^k) := by
  have hs (p) (hp : IsPrime p) (hd : p∣2^k) : p=2 := by
    have he := twoPrime.power_cover 2 k p hp.large hd
    rcases he with hh|hh <;> exact ((hp.factors 2 hh).resolve_left (by decide)).symm
  rintro ⟨p,q,_,hp,hq,_,hi,_,_,hd,he,_⟩
  exact hi ((hs p hp hd).trans (hs q hq he).symm)

/-- Uniformly in the odd cofactor, large binary exponents of a low
doubling index force an earlier low at a Mersenne number with five large factors. -/
theorem AboveTwo.mersenne_power (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n k d, Prior n → w≤k → ¬2∣d → 2*(d*2^k)<n → Q 2 (d*2^k)≤b →
      IsPrime k ∧ k%4=1 ∧ Q 2 (2^k-1)≤b ∧ a (2^k-1)≤b*modulus (2^k-1) ∧
      ∃ l : List Nat, PrimesOver l t ∧ l.prod=2^k-1 ∧ l.length=5 := by
  obtain ⟨u,hu⟩ := hg.mersenne_prime b
  obtain ⟨v,hv⟩ := hg.mersenne_five b t
  obtain ⟨w,hw⟩ := hg.low_previous b
  refine ⟨u+v+w+4,?_⟩
  intro n k d h hk ho hn hc
  have hi := Nat.lt_two_pow_self (n:=k)
  have hh := Nat.le_mul_of_pos_left (2^k) (by omega : 0<d)
  have hd := Nat.pow_dvd_pow 2 (by omega : 1≤k)
  rw [Nat.pow_one] at hd
  have hl := Nat.le_trans (h.scale twoPrime (by omega) (by omega) (.inr ho) hn) hc
  have hb := hw n _ h (by omega) (by omega) hl (two_power_not_three k)
  have hs : OddBand n b (2^k-1) := ⟨h,⟨by omega,by omega,hb⟩,by omega⟩
  have hp := (hu n _ hs (by omega)).1
  obtain ⟨hr,hm,he⟩ := hv n _ hs hp (by omega)
  exact ⟨hp,hr,hb,hm,he⟩

end A211384Rounding
#print axioms A211384Rounding.two_power_not_three
#print axioms A211384Rounding.AboveTwo.mersenne_power
