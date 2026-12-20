import A211384Track22FiniteTieFundBasis

/-!
# An exclusive source reaches the full valuation at exactly one chosen deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_fund_source_inside (hp : IsPrime p) (hx : 0<x) (ht : IsPrime t)
    (hd : t∣Q p x) (hv : d∣x) (hh : 0<d) (hj : d<x)
    (hc : ¬t∣a (p*x)/a (p*d)) :
    ∃ i u, SideSource p x t i u ∧ i∣d := by
  have hp' := hp.large
  have h₁ := Nat.mul_pos (by omega : 0<p) hx
  have h₂ := Nat.mul_pos (by omega : 0<p) hh
  have h₃ := Nat.mul_dvd_mul_left p hv
  have h₄ := Nat.dvd_mul_right_of_dvd hd (a x)
  rw [quot] at h₄
  have h₅ : a (p*x)/a (p*d)*a (p*d)=a (p*x) := Nat.div_mul_cancel (divides h₃)
  have h₆ := (ht.coprime_of_not_dvd hc).dvd_of_dvd_mul_left (h₅.symm ▸ h₄ :
    t∣a (p*x)/a (p*d)*a (p*d))
  obtain ⟨j,_,hj',hm,hg⟩ := source_exists h₂ ht h₆
  have ha : ¬t∣a (p*x)/a j := by
    intro ha
    apply hm
    apply (ht.coprime_of_not_dvd hc).dvd_of_dvd_mul_left
    have hz := positive (Nat.pos_of_dvd_of_pos hj' h₂)
    apply Nat.dvd_of_mul_dvd_mul_right hz
    rw [Nat.mul_assoc,Nat.div_mul_cancel (divides hj'),h₅]
    have hh' := Nat.mul_dvd_mul_right ha (a j)
    rwa [Nat.div_mul_cancel (divides (Nat.dvd_trans hj' h₃))] at hh'
  have hv' := Nat.dvd_trans hj' h₃
  obtain ⟨i,u,rfl,hu,hn⟩ := source_form hp hv'
    (source_separate h₁ (Nat.dvd_mul_left ..) hd ha)
  have hi := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<p) hj'
  have hy := Nat.le_of_dvd hh hi
  have hz := Nat.pos_of_dvd_of_pos hi hh
  have he : 1<u := by
    apply Nat.lt_of_mul_lt_mul_right (a:=i)
    rw [Nat.one_mul,←hu]
    omega
  rw [hu,Nat.mul_left_comm] at ha
  exact ⟨i,u,⟨hu,hz,he,hn,hg,ht.coprime_of_not_dvd ha⟩,hi⟩

theorem TieExclusive.cut (h : TieExclusive p x b d t l) (h₀ : TieBasis p x b l)
    (hp : IsPrime p) (hx : 0<x) (hj : j∈l) (hv : j≠d) :
    t∣a (p*x)/a (p*j) := by
  by_contra! ht
  have hh := h₀.deleted _ hj
  obtain ⟨i,u,hs,hi⟩ := tie_fund_source_inside hp hx h.prime
    (Nat.dvd_trans h.unpaid (residual_dvd ..)) hh.dvd (Nat.pos_of_dvd_of_pos hh.dvd hx)
    (hh.lt hx) ht
  exact hv (h.unique _ hj i u hs hi)

theorem TieExclusive.ne (h : TieExclusive p x b d t l) (hj : j∈l) (hv : j≠d)
    (hh : TieExclusive p x b j s l) : s≠t := by
  rintro rfl
  obtain ⟨i,u,hs,hi⟩ := hh.source
  exact hv (h.unique j hj i u hs hi)

end A211384Rounding
#print axioms A211384Rounding.tie_fund_source_inside
#print axioms A211384Rounding.TieExclusive.cut
#print axioms A211384Rounding.TieExclusive.ne
