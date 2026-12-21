import A211384Track22FiniteGreedyOriginTollCancel

/-!
# The lower boundary can occur only when another selected row deletes the repeated prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_till_one (hl : ∀ j∈l,0<j) (hi : i∈l) :
    u∈originTill 1 l i ↔ u∣i ∧ ∀ j∈l,j≠i → ¬u∣j := by
  simp only [origin_till_iff (by decide : 0<1) hl hi,Nat.one_mul]

theorem origin_till_outer (hp : IsPrime p) (hl : ∀ j∈l,0<j) (hi : i∈l) :
    u∈originUpperRim p l i ↔ ∃ v∈originTill 1 l i,u=p*v ∧ ¬p*v∣i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hm : ∀ v,p*v∈originTill p l i ↔ v∈originTill 1 l i := by
    intro v
    simpa only [Nat.mul_one] using origin_till_lift (u:=v) hp (by decide : 0<1) hl hi
  rw [originUpperRim,Finset.mem_sdiff]
  constructor
  · rintro ⟨hu,he⟩
    have hv : p∣u := by
      by_contra h
      exact he ((origin_till_free hp hl hi h).mp hu)
    obtain ⟨v,rfl⟩ := hv
    refine ⟨v,(hm v).mp hu,rfl,?_⟩
    intro hd
    apply he
    exact (origin_till_one hl hi).mpr ⟨hd,fun j hj hn hh=>
      ((origin_till_iff hp' hl hi).mp hu).2 j hj hn (Nat.dvd_mul_left_of_dvd hh _)⟩
  rintro ⟨v,hv,rfl,hh⟩
  exact ⟨(hm v).mpr hv,fun hu=>hh ((origin_till_one hl hi).mp hu).1⟩

theorem origin_till_inner (hp : IsPrime p) (hz : 0<z) (hl : l⊆primeRows z) (hi : i∈l) :
    u∈originLowerRim p l i ↔ u∈originTill 1 l i ∧ ∃ j∈l,j≠i ∧ z=p*j := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hv : ∀ j∈l,0<j := fun _ hj=>((prime_rows_iff hz).mp (hl hj)).1.1
  have hu : ∀ u∈originTill 1 l i,u∣z :=
    fun _ hu=>Nat.dvd_trans ((origin_till_one hv hi).mp hu).1
      ((prime_rows_iff hz).mp (hl hi)).1.2.2
  rw [originLowerRim,Finset.mem_sdiff]
  constructor
  · rintro ⟨hw,he⟩
    have hb := (origin_till_one hv hi).mp hw
    rw [origin_till_iff hp' hv hi] at he
    push Not at he
    obtain ⟨j,hj,hn,hd⟩ := he (Nat.dvd_mul_left_of_dvd hb.1 p)
    refine ⟨hw,j,hj,hn,?_⟩
    have h₁ := (prime_rows_iff hz).mp (hl hj)
    have h₂ : p∣z/j := by
      by_contra h
      have hx : u∣(z/j)*j := by rw [h₁.1.complement.2.2];exact hu _ hw
      have hg := Nat.dvd_gcd hd hx
      rw [Nat.gcd_mul_right,(hp.coprime_of_not_dvd h).gcd_eq_one,Nat.one_mul] at hg
      exact hb.2 j hj hn hg
    rw [(Nat.prime_dvd_prime_iff_eq (prime_iff.mp hp) (prime_iff.mp h₁.2)).mp h₂,
      h₁.1.complement.2.2]
  rintro ⟨hw,j,hj,hn,he⟩
  exact ⟨hw,fun hh=>((origin_till_iff hp' hv hi).mp hh).2 j hj hn (he ▸ hu _ hw)⟩

end A211384Rounding
#print axioms A211384Rounding.origin_till_outer
#print axioms A211384Rounding.origin_till_inner
