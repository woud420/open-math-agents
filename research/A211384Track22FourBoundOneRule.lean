import A211384Track22FourBoundOneGain

/-!
# A quantitative obstruction at three unbounded deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem AboveTwo.single_junction (hg : AboveTwo) (hp : IsPrime p) (hi : 17≤p)
    (b c : Nat) :
    ∃ t, ∀ n x y z A, OddBand n b (p*A) → x∣A → y∣A → z∣A →
      t≤x → 2*(p*x)+100≤y → 8193*y≤z → 2*z+100≤p*y → p*(y*y)≤z*z →
      2*(p*z)+100≤A → Q p A≤c*(Q p x*(Q p y*Q p z)) → False := by
  obtain ⟨k,m,hk⟩ := off_five_plan hp hi
  let C := b^((2*(k+1)+2)*2+1)*c
  let B := b^(6*p+10)*C
  obtain ⟨t,ht⟩ := hg.triples.isolated (B+b)
  refine ⟨t+10000,?_⟩
  intro n x y z A h hd he hf hx h₁ h₂ h₃ h₄ h₅ hm
  have hh := Nat.le_mul_of_pos_left x (by omega : 0<p)
  have hv := Nat.le_mul_of_pos_left z (by omega : 0<p)
  have hy := Nat.le_mul_of_pos_left y (by omega : 0<p)
  have ha := h.inside (Nat.mul_dvd_mul_left p hd) (by omega)
  have hb := h.inside (Nat.mul_dvd_mul_left p he) (by omega)
  have hc := h.inside (Nat.mul_dvd_mul_left p hf) (by omega)
  have ho := ha.cancel (by omega)
  have hu := hb.cancel (by omega)
  have hw := hc.cancel (by omega)
  have hq := h.before.single_gain (by omega) hp.large h₁ h₂ h₃ h₄ hc.low.2.1
    ho.2.2 ha.low.2.2 hu.2.2 hw.2.2 hb.low.2.2 hc.low.2.2
  have hs := h.before.off_five_square hi hk (by omega) h₅ h.low.2.1 hw.2.2
    hc.low.2.2 (h.cancel (by omega)).2.2 h.low.2.2
  have h₆ := Nat.le_trans hs (Nat.mul_le_mul_left _ hm)
  rw [Nat.pow_two,←Nat.mul_assoc _ c,←Nat.mul_assoc (Q p x),←Nat.mul_assoc] at h₆
  have h₇ := Nat.le_of_mul_le_mul_right h₆ (q_pos (by omega : 0<p) (by omega : 0<z))
  have h₈ := Nat.le_trans hq (Nat.mul_le_mul_left _ h₇)
  rw [←Nat.mul_assoc (b^(6*p+10))] at h₈
  have h₉ : Q 2 ((y+1)/2)≤B := Nat.le_of_mul_le_mul_right h₈
    (Nat.mul_pos (q_pos (by omega) (by omega)) (q_pos (by omega) (by omega)))
  exact ht n ((y+1)/2) y h.before (by omega) (by omega) (by omega) hu.2.1
    (by omega) (Nat.le_trans hu.2.2 (by omega))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.single_junction
