import A211384Track22FiniteGreedyOriginDampedPaths

/-!
# Independent large powers at all selected deletions and a lifted connection across every cut
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e : Finset Nat} {D C W : Nat → Nat}

theorem OriginLeast.delta (h : OriginLeast D C W 1 l) (hi : i∈l)
    (hd : 0<l.lcm D) (hc : 0<l.lcm C) :
    W i*originDelta C l i < originDelta D l i := by
  by_cases he : 2≤l.card
  · exact (h.row hi he hd hc).1
  have := Finset.card_pos.mpr h.1
  obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (show l.card=1 by omega)
  obtain rfl := Finset.mem_singleton.mp hi
  simpa [OriginBloc,originDelta,residual] using h.2.1

def originLowD (p z b : Nat) := originDamped p z (Nat.lcmUpto b)
def originHighD (p q z b : Nat) := originUpperDamped p q z (Nat.lcmUpto b)

def OriginNetwork (p q z b d k : Nat) (l : Finset Nat) :=
  l⊆primeRows z ∧ l.Nonempty ∧
    (∀ i∈l,originWeight z d k i*originDelta (originHighD p q z b) l i <
      originDelta (originLowD p z b) l i ∧
      ∀ t, IsPrime t → t∣originDelta (originLowD p z b) l i →
        ∃ u n,0<u ∧ u∣i ∧ (∀ j∈l,j≠i → ¬u∣j) ∧ 0<n ∧ b<t^n ∧
          t^n∣multiplier (p*u) ∧ t^n∣cofaceFree p z u) ∧
    (∀ i∈l,∀ j∈l,i≠j → Nat.Coprime (originDelta (originLowD p z b) l i)
      (originDelta (originLowD p z b) l j)) ∧
    ∀ e⊆l,e.Nonempty → (l \ e).Nonempty →
      ∃ i∈l \ e,∃ j∈e,OriginPath p q z b i j ∨ OriginPath p q z b j i

theorem origin_damped_network (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hl : l⊆primeRows z)
    (h : OriginLeast (originLowD p z b) (originHighD p q z b) (originWeight z d k) 1 l) :
    OriginNetwork p q z b d k l := by
  have hd := (origin_damped_all (Nat.zero_lt_of_lt hp.large) hz hl (Nat.lcmUpto b)).1
  have hc := (origin_upper_damped_all (B:=Nat.lcmUpto b)
    hp.large (Nat.zero_lt_of_lt hq.large) hz hl).1
  refine ⟨hl,h.1,fun i hi=>⟨h.delta hi hd hc,fun _ ht=>origin_delta_witness hp hz hl hi ht⟩,?_,?_⟩
  · intro i hi j hj hne
    have hv := origin_tag_pair hd hi hj hne (fun _=>1)
    have hu : ∀ i,originTag (originLowD p z b) (fun _=>1) l i=originDelta (originLowD p z b) l i := by
      intro i
      simp [originTag,originDelta,residual]
    rw [←hu i,←hu j]
    exact hv
  intro e he h₁ h₂
  have hu := h.split he h₁ h₂ hd
  rw [Nat.one_mul] at hu
  have hv := Nat.pos_of_dvd_of_pos (Finset.lcm_dvd
    (fun _ h=>Finset.dvd_lcm (Finset.sdiff_subset (t:=e) h))) hd
  obtain ⟨t,n,ht,hn,ha,hh⟩ := corner_factor (Nat.zero_lt_of_lt hu)
    (Nat.gcd_pos_of_pos_left _ hv) (fun h=>Nat.not_le_of_gt hu (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ hv) h))
  have h₃ := Nat.dvd_trans ha (Nat.gcd_dvd_left ..)
  have h₄ := Nat.dvd_trans ha (Nat.gcd_dvd_right ..)
  have hh₁ : 0<(l \ e).lcm (originHighD p q z b) :=
    Nat.pos_of_dvd_of_pos (Finset.lcm_dvd (fun _ h=>Finset.dvd_lcm (Finset.sdiff_subset h))) hc
  have hh₂ : 0<e.lcm (originHighD p q z b) :=
    Nat.pos_of_dvd_of_pos (Finset.lcm_dvd (fun _ h=>Finset.dvd_lcm (he h))) hc
  obtain ⟨i,hi,hi'⟩ := origin_bloc_choose hh₁ ht hn h₃
  obtain ⟨j,hj,hj'⟩ := origin_bloc_choose hh₂ ht hn h₄
  have h₅ := (prime_rows_iff hz).mp (hl (Finset.sdiff_subset hi))
  have h₆ := (prime_rows_iff hz).mp (hl (he hj))
  have hu' {i : Nat} (hi : i∈l) (hv : t^n∣originHighD p q z b i) (he : ¬t^n∣originLowD p z b i) :
      (originLowD p z b i).factorization t<(originHighD p q z b i).factorization t := by
    have hh := ((prime_iff.mp ht).pow_dvd_iff_le_factorization (k:=n)
      (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) hd).ne')
    exact lt_of_lt_of_le (Nat.lt_of_not_ge (fun h=>he (hh.mpr h)))
      (((prime_iff.mp ht).pow_dvd_iff_le_factorization
        (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) hc).ne').mp hv)
  refine ⟨i,hi,j,hj,?_⟩
  by_cases ht' : t^n∣originLowD p z b i
  · have h₇ : ¬t^n∣originLowD p z b j := fun h=>hh
      (Nat.dvd_gcd (Nat.dvd_trans ht' (Finset.dvd_lcm hi)) (Nat.dvd_trans h (Finset.dvd_lcm hj)))
    exact .inr (origin_path hp hq hz h₆ h₅ ht (hu' (he hj) hj' h₇) (Nat.dvd_of_pow_dvd hn hi'))
  exact .inl (origin_path hp hq hz h₅ h₆ ht (hu' (Finset.sdiff_subset hi) hi' ht')
    (Nat.dvd_of_pow_dvd hn hj'))

end A211384Rounding
#print axioms A211384Rounding.origin_damped_network
