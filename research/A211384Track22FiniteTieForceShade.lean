import A211384Track22FiniteTieForceVisible

/-!
# Prime power deletions with an arbitrary repetition count
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieShade (p x w r : Nat) :=
  if tieChunk w r∣x then Q p (x/tieChunk w r) else 1

def tieShadow (p x w : Nat) := ∏ r ∈ x.primeFactors, tieShade p x w r^tieWeight x r

theorem tie_shade_pos (hp : 0<p) (hx : 0<x) (w r : Nat) : 0<tieShade p x w r := by
  rw [tieShade]
  split
  · rename_i hd
    exact q_pos hp (Nat.div_pos (Nat.le_of_dvd hx hd) (Nat.pos_of_dvd_of_pos hd hx))
  exact Nat.zero_lt_one

theorem tie_shadow_pos (hp : 0<p) (hx : 0<x) (w : Nat) : 0<tieShadow p x w :=
  Finset.prod_pos fun _ _=>Nat.pow_pos (tie_shade_pos hp hx _ _)

theorem tie_chunk_not_all (hp : IsPrime p) (hs : SmallFour (p*x))
    (hr : r∈x.primeFactors) (w : Nat) (hd : tieChunk w r∣x) :
    1<x/tieChunk w r := by
  have hv := Nat.mem_primeFactors.mp hr
  have hx : 0<x := by omega
  have hh := Nat.div_pos (Nat.le_of_dvd hx hd) (Nat.pos_of_dvd_of_pos hd hx)
  obtain ⟨a,b,c,d,ha,hb,hc,_,h₁,h₂,_⟩ := hs
  have hs : ∃ s, Factor (p*x) s ∧ s≠p ∧ s≠r := by
    by_cases h₃ : a≠p ∧ a≠r
    · exact ⟨a,ha,h₃⟩
    by_cases h₄ : b≠p ∧ b≠r
    · exact ⟨b,hb,h₄⟩
    exact ⟨c,hc,by omega,by omega⟩
  obtain ⟨s,hs,he,hg⟩ := hs
  by_contra! hl
  have he' := Nat.mul_div_cancel' hd
  rw [show x/tieChunk w r=1 by omega,Nat.mul_one] at he'
  have ht' := (prime_iff.mp hs.prime).dvd_mul.mp hs.dvd
  have h₅ : ¬s∣p := fun hh=>he ((hp.factors _ hh).resolve_left (by have := hs.prime.large;omega))
  have hv' := ht'.resolve_left h₅
  rw [←he',tieChunk] at hv'
  exact hg (((prime_iff.mpr hv.1).factors _ ((prime_iff.mp hs.prime).dvd_of_dvd_pow hv')).resolve_left
    (by have := hs.prime.large;omega))

theorem Prior.tie_shade_price (h : Prior n) (hp : IsPrime p)
    (hx : 0<x) (hs : SmallFour (p*x)) (hv : x≤v) (hn : v<n) (hr : r∈x.primeFactors) :
    tieShade p x (tieThreshold p t) r^t≤a v := by
  rw [tieShade]
  split
  · rename_i hd
    have hi := tie_chunk_not_all hp hs hr _ hd
    apply Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0<x/tieChunk (tieThreshold p t) r)))
    apply h.tie_repeat_fee hp.large hi _ hn
    apply Nat.le_trans (Nat.mul_le_mul_right _ (tie_chunk_price p t hr))
    rw [Nat.mul_div_cancel' hd]
    exact hv
  rw [Nat.one_pow]
  exact positive (by omega)

end A211384Rounding
#print axioms A211384Rounding.tie_shade_pos
#print axioms A211384Rounding.tie_shadow_pos
#print axioms A211384Rounding.tie_chunk_not_all
#print axioms A211384Rounding.Prior.tie_shade_price
