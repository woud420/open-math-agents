import A211384Track22FourOddDivide

/-!
# A ratio below six determines three residues modulo three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fo_residue (hp : IsPrime p) (hq : IsPrime q) (hs : IsPrime s)
    (h₁ : 3<p) (h₂ : 3<q) (h₃ : 3<s)
    (h₄ : ¬3∣p*s-1) (h₅ : ¬3∣q*s-1) (h₆ : ¬3∣p*(q*s)-1) :
    p%3=1 ∧ q%3=1 ∧ s%3=2 := by
  have ha : ¬3∣p := by intro hd;rcases hp.factors 3 hd with hl|hl <;> omega
  have hb : ¬3∣q := by intro hd;rcases hq.factors 3 hd with hl|hl <;> omega
  have hc : ¬3∣s := by intro hd;rcases hs.factors 3 hd with hl|hl <;> omega
  have hi := Nat.le_mul_of_pos_right p (by omega : 0<s)
  have hj := Nat.le_mul_of_pos_right q (by omega : 0<s)
  have hk := Nat.le_mul_of_pos_right p (by omega : 0<q*s)
  have ha' : (p*s)%3≠1 := by omega
  have hb' : (q*s)%3≠1 := by omega
  have hc' : (p*(q*s))%3≠1 := by omega
  rw [Nat.mul_mod] at ha' hb' hc'
  rw [Nat.mul_mod q s] at hc'
  have hu : p%3=1 ∨ p%3=2 := by omega
  have hv : q%3=1 ∨ q%3=2 := by omega
  have hw : s%3=1 ∨ s%3=2 := by omega
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> rcases hw with hw|hw <;>
    rw [hu,hw] at ha' <;> rw [hv,hw] at hb' <;> rw [hu,hv,hw] at hc' <;>
    first | exact False.elim (ha' (by decide)) | exact False.elim (hb' (by decide)) |
      exact False.elim (hc' (by decide)) | omega

theorem FoRules.last_ratio (h : FoRules n b x t) (hp : Factor x p) (hq : Factor x q)
    (hr : Factor x r) (hs : Factor x s) (ht : t≤p) (hi : p<q) (hj : q<r) (hk : r<s)
    (hh : s≤6*r) : p%3=1 ∧ q%3=1 ∧ s%3=2 := by
  have hl := h.lim
  apply fo_residue hp.prime hq.prime hs.prime (by omega) (by omega) (by omega)
  · intro he
    have hv := h.pair hp hs (by omega)
    exact h.third_gap (by omega) (by omega) hs.prime hk hh hv.2.2 hv.2.1
      (h.pair hp hr (by omega)).2.2 he (h.pairThird _ _ hp hs ht (by omega) he)
  · intro he
    have hv := h.pair hq hs (by omega)
    exact h.third_gap (by omega) (by omega) hs.prime hk hh hv.2.2 hv.2.1
      (h.pair hq hr hj).2.2 he (h.pairThird _ _ hq hs (by omega) (by omega) he)
  intro he
  have hv := h.triple hp hq hs hi (by omega)
  have hu := h.triple hp hq hr hi hj
  have hy := h.third _ _ _ hp hq hs ht hi (by omega) he
  have hh' := Nat.le_mul_of_pos_right p (by omega : 0<q)
  rw [←Nat.mul_assoc] at hv hu hy he
  exact h.third_gap (by omega) (by omega) hs.prime hk hh hv.2.2 hv.2.1 hu.2.2 he hy

end A211384Rounding
#print axioms A211384Rounding.fo_residue
#print axioms A211384Rounding.FoRules.last_ratio
