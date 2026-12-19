import A211384Track22ThirtyNine

/-!
# Uniqueness of a large repeated prime at a low odd index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem square_residue (hp : 5<p) (hr : IsPrime p) (he : (p*p)%15≠1) :
    (p*p)%15=4 := by
  have h₁ : ¬3∣p := by intro hh;rcases hr.factors _ hh with hh|hh <;> omega
  have h₂ : ¬5∣p := by intro hh;rcases hr.factors _ hh with hh|hh <;> omega
  have hh : p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=7 ∨ p%15=8 ∨
      p%15=11 ∨ p%15=13 ∨ p%15=14 := by omega
  rw [Nat.mul_mod] at he ⊢
  rcases hh with h|h|h|h|h|h|h|h <;> rw [h] at he ⊢ <;>
    first | rfl | exact False.elim (he (by decide))

theorem no_three_double (hp : IsPrime p) (hq : IsPrime q) :
    ¬ThreeDistinct (p*p*(q*q)) := by
  have hh (r) (hr : IsPrime r) (hd : r∣p*p*(q*q)) : r=p ∨ r=q := by
    by_cases he : r∣p*p
    · exact .inl ((prime_two_factors hr hp hp he).elim id id)
    exact .inr ((prime_two_factors hr hq hq
      ((hr.coprime_of_not_dvd he).dvd_of_dvd_mul_left hd)).elim id id)
  rintro ⟨r,s,t,hr,hs,ht,hi,hj,hk,hd,he,hf⟩
  have := hh r hr hd
  have := hh s hs he
  have := hh t ht hf
  omega

theorem AboveTwo.one_repeat (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x p q, OddBand n b x → IsPrime p → IsPrime q → t≤p → t≤q →
      p*p∣x → q*q∣x → p=q := by
  obtain ⟨t,ht⟩ := hg.fifteen_pair b
  refine ⟨t+6,?_⟩
  intro n x p q h hp hq hl hi hd he
  have hh (r) (hr : IsPrime r) (hs : t+6≤r) (hd : r*r∣x) : (r*r)%15=4 := by
    have := Nat.le_mul_of_pos_right r (by omega : 0<r)
    obtain ⟨_,hn,hc⟩ := h.part hd (by omega)
    exact square_residue (by omega) hr (ht n _ h.before (by omega) hn hc (no_three_pair hr hr))
  apply Classical.byContradiction
  intro hne
  have hc := hp.coprime_of_not_dvd (fun he => hne ((hq.factors _ he).resolve_left (by omega)))
  have hf := ((hc.mul_right hc).mul_left (hc.mul_right hc)).mul_dvd_of_dvd_of_dvd hd he
  have ha := Nat.le_mul_of_pos_right p (by omega : 0<p)
  have hb := Nat.le_mul_of_pos_right (p*p) (Nat.mul_pos (by omega : 0<q) (by omega : 0<q))
  obtain ⟨_,hn,hc'⟩ := h.part hf (by omega)
  apply ht n _ h.before (by omega) hn hc' (no_three_double hp hq)
  rw [Nat.mul_mod,hh p hp hl hd,hh q hq hi he]

end A211384Rounding
#print axioms A211384Rounding.square_residue
#print axioms A211384Rounding.no_three_double
#print axioms A211384Rounding.AboveTwo.one_repeat
