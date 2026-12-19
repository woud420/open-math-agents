import A211384Track22FourListCosts

/-!
# Three deletion costs allowing a repeated prime factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

def FourSupport (p q r s x : Nat) :=
  ∀ i, IsPrime i → i∣x → i=p ∨ i=q ∨ i=r ∨ i=s

theorem four_list_upper (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hs : IsPrime s) (hx : 0<x) (hh : FourSupport p q r s x)
    (hi : p<q) (hj : q<r) (hk : r<s)
    (hm : a (p*(q*(r*(s*x))))≤b*modulus (p*(q*(r*(s*x))))) :
    Q p (q*(r*(s*x)))≤b*(Q p (r*(s*x))*(Q p (q*(s*x))*Q p (q*(r*x)))) := by
  have h₁ := hp.large
  have hv := Nat.mul_pos (by omega : 0<q) (Nat.mul_pos (by omega : 0<r)
    (Nat.mul_pos (by omega : 0<s) hx))
  have he (d) : d∈[r*(s*x),q*(s*x),q*(r*x)] ↔ Removed p (q*(r*(s*x))) d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨q,hq,by omega,rfl⟩
      · exact ⟨r,hr,by omega,by ac_rfl⟩
      · exact ⟨s,hs,by omega,by ac_rfl⟩
    rintro ⟨t,ht,ht',hd⟩
    have hlo := ht.large
    have ha : t=q ∨ t=r ∨ t=s := by
      by_cases h₀ : t∣q
      · exact .inl ((hq.factors _ h₀).resolve_left (by omega))
      have h₂ : t∣r*(s*x) := (ht.coprime_of_not_dvd h₀).dvd_of_dvd_mul_left ⟨d,hd⟩
      by_cases h₃ : t∣r
      · exact .inr (.inl ((hr.factors _ h₃).resolve_left (by omega)))
      have h₄ := (ht.coprime_of_not_dvd h₃).dvd_of_dvd_mul_left h₂
      by_cases h₅ : t∣s
      · exact .inr (.inr ((hs.factors _ h₅).resolve_left (by omega)))
      have := hh t ht ((ht.coprime_of_not_dvd h₅).dvd_of_dvd_mul_left h₄)
      omega
    rcases ha with rfl|rfl|rfl
    · exact .inl (Nat.eq_of_mul_eq_mul_left (by omega) hd.symm)
    · rw [Nat.mul_left_comm] at hd
      exact .inr (.inl (Nat.eq_of_mul_eq_mul_left (by omega) hd.symm))
    · rw [Nat.mul_left_comm r t,Nat.mul_left_comm q t] at hd
      exact .inr (.inr (Nat.eq_of_mul_eq_mul_left (by omega) hd.symm))
  simpa only [fee_cons,fee_nil,Nat.mul_one] using deletion_bound hp hv he hm

end A211384Rounding
#print axioms A211384Rounding.four_list_upper
