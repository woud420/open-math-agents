import A211384Track22FiniteGreedyOriginBlocReverse

/-!
# Independent earlier multipliers with a strict gain across every split
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginSingleton (p q z d k : Nat) :=
  ∃ i∈primeRows z,d*(z/i)^k*cofaceAsk q p z i<cofaceFree p z i ∧
    d*(z/i)^k*G p (z/i) i<G p (z/i) (q*i)

def OriginTeam (p q z b d k : Nat) (l : Finset Nat) :=
  l⊆primeRows z ∧ 2≤l.card ∧
  (∀ i∈l,OriginTagged p q z b l i ∧
    originWeight z d k i<originRowTag p q z l i ∧
    originRowTag p q z l i∣residual (originOther p q z l i) (Q q (p*i))) ∧
  (∀ i∈l,∀ j∈l,i≠j → Nat.Coprime (originRowTag p q z l i) (originRowTag p q z l j)) ∧
  ∀ e⊆l,e.Nonempty → (l \ e).Nonempty →
    Nat.lcmUpto b*Nat.gcd (faceOld p z (l \ e)) (faceOld p z e) <
      Nat.gcd (faceNext p q z (l \ e)) (faceNext p q z e) ∧
    ∃ i∈l \ e,∃ j∈e,∃ t n,IsPrime t ∧ 0<n ∧ b<t^n ∧
      t^n∣Nat.gcd (cofaceAsk q p z i) (cofaceAsk q p z j) ∧
      (t^n∣residual (Q q (p*i)) (Q q z) ∨ t^n∣residual (Q q (p*j)) (Q q z))

theorem Peak.origin_team (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hb : Nat.lcmUpto b^(z.log2+1)≤d) (hd : Nat.lcmUpto b*c≤d)
    (hw : d^(primeRows z).card*z^k≤Nat.lcmUpto b*slots p q z) :
    OriginSingleton p q z c k ∨ ∃ l,OriginTeam p q z b d k l := by
  obtain ⟨l,hl,ht⟩ := h.origin_bloc hz hs hf (Nat.lcmUpto_pos _) hw
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  by_cases he : l.card<2
  · obtain ⟨i,hi,hv⟩ := ht.hit he hd
    have hu := (prime_rows_iff hz').mp (hl hi)
    have hi' := rise_cut_large h.base (fun h=>hc (prime_iff.mp h)) hu
    have hh := h.before _ _ _ h.pair hi' (Nat.mul_lt_mul_of_pos_left hu.1.2.1 (Nat.mul_pos hp hq))
    refine .inl ⟨i,hl hi,hv,?_⟩
    apply coface_exception hp hq (Nat.zero_lt_of_lt hu.2.large) hu.1.1 hh
    rwa [hu.1.complement.2.2]
  have hh := Nat.le_of_not_lt he
  have hu := face_old_pos hp hz' hl
  have hv := face_new_pos h.pair.left.large hq hz' hl
  refine .inr ⟨l,hl,hh,?_,fun _ hi _ hj hn=>origin_tag_pair hu hi hj hn _,?_⟩
  · intro i hi
    have ha := ht.tag hi hh hu hv
    have hx := (prime_rows_iff hz').mp (hl hi)
    have hh' := le_trans hb (Nat.le_mul_of_pos_right d
      (Nat.pow_pos (n:=k) (Nat.zero_lt_of_lt hx.2.large)))
    exact ⟨origin_tag_source h.pair.left hz' hl hi (lt_of_le_of_lt hh' ha),
      ha,origin_tag_route hp hq hz' hl hi⟩
  intro e he h₁ h₂
  obtain ⟨i,hi,j,hj,t,n,h₃,h₄,h₅,h₆⟩ := ht.bridge he h₁ h₂ hu hv
  exact ⟨ht.split he h₁ h₂ hu,i,hi,j,hj,t,n,h₃,h₄,h₅,Nat.dvd_trans h₆ (residual_dvd ..),
    origin_bloc_across hp hq hz' (Finset.Subset.trans Finset.sdiff_subset hl)
      (Finset.Subset.trans he hl) hi hj h₃ h₆⟩

theorem Peak.origin_team_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hb : Nat.lcmUpto b^(z.log2+1)≤d) (hd : Nat.lcmUpto b*c≤d)
    (hw : d^(primeRows z).card*z^k≤Nat.lcmUpto b*slots p q z)
    (hn : ¬OriginSingleton p q z c k) (he : ∀ l,¬OriginTeam p q z b d k l) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨l,hl⟩ := (h.origin_team hz hc hs hf hb hd hw).resolve_left hn
  exact he _ hl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_team_descent
#print axioms A211384Rounding.Peak.origin_team
