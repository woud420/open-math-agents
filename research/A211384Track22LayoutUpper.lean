import A211384Track22LayoutMax

/-!
# The four deletions when all five primes are distinct
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem FiveFactors.upper (hf : FiveFactors y p q r s u)
    (hm : a y≤b*modulus y) :
    Q p (q*(r*(s*u)))≤b*(Q p (r*(s*u))*(Q p (q*(s*u))*(Q p (q*(r*u))*Q p (q*(r*s))))) := by
  obtain ⟨hp,hq,hr,hs,hu⟩ := hf.primes
  obtain ⟨hi,hj,hk,hl⟩ := hf.order
  have h₀ := hp.large
  have hv := Nat.mul_pos (by omega : 0<q) (Nat.mul_pos (by omega : 0<r)
    (Nat.mul_pos (by omega : 0<s) (by omega : 0<u)))
  have he (d) :
      d∈[r*(s*u),q*(s*u),q*(r*u),q*(r*s)] ↔ Removed p (q*(r*(s*u))) d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨q,hq,by omega,rfl⟩
      · exact ⟨r,hr,by omega,by ac_rfl⟩
      · exact ⟨s,hs,by omega,by ac_rfl⟩
      · exact ⟨u,hu,by omega,by ac_rfl⟩
    rintro ⟨t,ht,_,hd⟩
    have hlo := ht.large
    have ha : t=q ∨ t=r ∨ t=s ∨ t=u := by
      by_cases h₁ : t∣q
      · exact .inl ((hq.factors _ h₁).resolve_left (by omega))
      have h₂ : t∣r*(s*u) := (ht.coprime_of_not_dvd h₁).dvd_of_dvd_mul_left ⟨d,hd⟩
      by_cases h₃ : t∣r
      · exact .inr (.inl ((hr.factors _ h₃).resolve_left (by omega)))
      have h₄ := (ht.coprime_of_not_dvd h₃).dvd_of_dvd_mul_left h₂
      by_cases h₅ : t∣s
      · exact .inr (.inr (.inl ((hs.factors _ h₅).resolve_left (by omega))))
      have h₆ := (ht.coprime_of_not_dvd h₅).dvd_of_dvd_mul_left h₄
      exact .inr (.inr (.inr ((hu.factors _ h₆).resolve_left (by omega))))
    rcases ha with rfl|rfl|rfl|rfl
    · exact .inl (Nat.eq_of_mul_eq_mul_left (by omega) hd.symm)
    · rw [Nat.mul_left_comm] at hd
      exact .inr (.inl (Nat.eq_of_mul_eq_mul_left (by omega) hd.symm))
    · rw [Nat.mul_left_comm r t,Nat.mul_left_comm q t] at hd
      exact .inr (.inr (.inl (Nat.eq_of_mul_eq_mul_left (by omega) hd.symm)))
    · rw [Nat.mul_comm s t,Nat.mul_left_comm r t,Nat.mul_left_comm q t] at hd
      exact .inr (.inr (.inr (Nat.eq_of_mul_eq_mul_left (by omega) hd.symm)))
  rw [hf.product] at hm
  simpa only [fee_cons,fee_nil,Nat.mul_one] using deletion_bound hp hv he hm

end A211384Rounding
#print axioms A211384Rounding.FiveFactors.upper
