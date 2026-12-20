import A211384Track22FiniteGreedyOriginPanelPrivate

/-!
# Independent charges on either side of each deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originBundle (p q z b : Nat) (l : Finset Nat) (i : Nat) :=
  originDelta (originLowD p z b) l i * originDelta (originLeafD q b) l i

def OriginPlacement (p q z : Nat) (l : Finset Nat) (i u : Nat) :=
  (u∣p*i ∧ ¬u∣z ∧ ¬p∣z/i ∧ ∀ j∈l,j≠i → ¬u∣p*j) ∨
  (u∣q*i ∧ ∀ j∈l,j≠i → ¬u∣q*j)

theorem OriginPlacement.off (hi : OriginPlacement p q z l i u) (hj : OriginPlacement p q z l j v)
    (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (hl : l⊆primeRows z)
    (hi' : i∈l) (hj' : j∈l) (hne : j≠i) : ¬u∣v := by
  have h₁ := ((prime_rows_iff hz).mp (hl hi')).1.2.2
  have h₂ := ((prime_rows_iff hz).mp (hl hj')).1.2.2
  intro hd
  rcases hi with ⟨hu,hu',_,hh⟩|⟨hu,hh⟩
  · rcases hj with ⟨hv,_⟩|⟨hv,_⟩
    · exact hh j hj' hne (Nat.dvd_trans hd hv)
    by_cases he : p=q
    · exact hh j hj' hne (by rw [he];exact Nat.dvd_trans hd hv)
    have h₃ := Nat.dvd_trans hd hv
    have h₄ : u∣p*z := Nat.dvd_trans hu (Nat.mul_dvd_mul_left _ h₁)
    have h₅ : u∣q*z := Nat.dvd_trans h₃ (Nat.mul_dvd_mul_left _ h₂)
    have h₆ := Nat.pos_of_dvd_of_pos h₄ (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hz)
    have h₇ := Nat.dvd_gcd ((residual_spec h₆).mpr h₄) ((residual_spec h₆).mpr h₅)
    rw [((Nat.coprime_primes (prime_iff.mp hp) (prime_iff.mp hq)).mpr he).gcd_eq_one] at h₇
    exact hu' (by have := (residual_spec h₆).mp h₇;simpa using this)
  rcases hj with ⟨hv,_,hz',_⟩|⟨hv,_⟩
  · exact origin_panel_swap hp hq h₁ h₂ hu (hh j hj' hne) hz hz' (Nat.dvd_trans hd hv)
  exact hh j hj' hne (Nat.dvd_trans hd hv)

theorem origin_panel_charge (hp : IsPrime p) (hq : 0<q) (hz : 0<z)
    (hl : l⊆primeRows z) (hi : i∈l) (ht : IsPrime t)
    (hd : t∣originBundle p q z b l i) :
    ∃ u n,0<u ∧ OriginPlacement p q z l i u ∧ 0<n ∧ b<t^n ∧ t^n∣multiplier u := by
  rcases (prime_iff.mp ht).dvd_mul.mp hd with h|h
  · obtain ⟨u,n,hu,hu',he,hn,hb,hm,hf⟩ := origin_delta_witness hp hz hl hi ht h
    have hv := Nat.zero_lt_of_lt hp.large
    have hx := Nat.lt_of_lt_of_le ht.large
      (Nat.le_of_dvd (coface_free_pos hv hu) (Nat.dvd_of_pow_dvd hn hf))
    obtain ⟨h₁,h₂⟩ := origin_panel_active hv ((prime_rows_iff hz).mp (hl hi)).1 hu' hx
    exact ⟨p*u,n,Nat.mul_pos hv hu,.inl ⟨Nat.mul_dvd_mul_left _ hu',h₂,h₁,
      fun j hj hne hh=>he j hj hne (Nat.dvd_of_mul_dvd_mul_left hv hh)⟩,hn,hb,hm⟩
  obtain ⟨u,n,hu,hu',he,hn,hb,hm,_⟩ := origin_leaf_witness hq hz hl hi ht h
  exact ⟨u,n,hu,.inr ⟨hu',he⟩,hn,hb,hm⟩

end A211384Rounding
#print axioms A211384Rounding.OriginPlacement.off
#print axioms A211384Rounding.origin_panel_charge
