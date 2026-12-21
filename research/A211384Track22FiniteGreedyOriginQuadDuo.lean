import A211384Track22FiniteGreedyOriginQuadCross

/-!
# A distinct pair of incomparable multiplier charges for every private prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_quad_duo (hp : IsPrime p) (hq : IsPrime q) (hne : p≠q)
    (hz : 0<z) (hl : l⊆primeRows z) (hi : i∈l) (ht : IsPrime t)
    (hd : t∣originQuadPrivate p q b l i)
    (he : ∀ j∈l,j≠i → ¬p∣z/j ∧ ¬q∣z/j) :
    OriginQuadPair p q z b t l i ∨ OriginQuadPair q p z b t l i := by
  rcases origin_quad_valuation (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large) hz hl hi ht hd with
    ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact .inl (origin_quad_meet hp hq hne hz hl hi ht h₁ h₂)
  · exact .inl (origin_quad_cross hp hq hz hl hi ht h₁ h₂ (fun _ h h'=> (he _ h h').2))
  rw [Nat.mul_comm p q] at h₂
  exact .inr (origin_quad_cross hq hp hz hl hi ht h₁ h₂ (fun _ h h'=> (he _ h h').1))

theorem origin_quad_many (hp : IsPrime p) (hq : IsPrime q) (hne : p≠q)
    (hz : 0<z) (hl : l⊆primeRows z) (hi : i∈l) (ht : IsPrime t)
    (hd : t∣originQuadPrivate p q b l i) (hp' : ¬p∣z) (hq' : ¬q∣z) :
    OriginQuadPair p q z b t l i ∨ OriginQuadPair q p z b t l i := by
  apply origin_quad_duo hp hq hne hz hl hi ht hd
  intro j hj _
  have hv := ((prime_rows_iff hz).mp (hl hj)).1.complement.2.1
  exact ⟨fun h=>hp' (Nat.dvd_trans h hv),fun h=>hq' (Nat.dvd_trans h hv)⟩

theorem OriginQuadSet.duo (hh : OriginQuadSet p q z b d k l)
    (hp : IsPrime p) (hq : IsPrime q) (hne : p≠q)
    (hz : 0<z) (hp' : ¬p∣z) (hq' : ¬q∣z) (hi : i∈l) :
    originWeight z d k i<originQuadPrivate p q b l i ∧
      ∀ t,IsPrime t → t∣originQuadPrivate p q b l i →
        OriginQuadPair p q z b t l i ∨ OriginQuadPair q p z b t l i :=
  ⟨hh.large (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large) hz hi,
    fun _ ht hd=>origin_quad_many hp hq hne hz hh.1 hi ht hd hp' hq'⟩

end A211384Rounding
#print axioms A211384Rounding.OriginQuadSet.duo
