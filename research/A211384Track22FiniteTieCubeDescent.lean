import A211384Track22FiniteTieCubeEither

/-!
# Descent under four thirds control of the fresh multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieSurge (p x v k : Nat) :=
  ∃ i e, 0< i ∧ i<x ∧ i∣x ∧ x^k< i^(k+1) ∧ (x/i)^(k+1)<x ∧
    e∣multiplier (p*i) ∧ e∣K p x ∧ (a v).log2^3<(e.log2+1)^3*(x/i)^4

theorem TieThirdSpike.large (h : TieThirdSpike p x v k) (hx : 0<x) :
    ∃ e, e∣Q 2 (x/3) ∧ e∣K p x ∧ 3∣x ∧ p=2 ∧ (a v).log2^3<(e.log2+1)^3*3^4 := by
  obtain ⟨rfl,hd,hh⟩ := h
  have ht := tie_gain_cover_three hx (by decide : 0<2)
    (by exact Nat.dvd_mul_left .. : a x∣tiePurse 2 x k) hd
  refine ⟨_,ht.2.2,?_,hd,rfl,hh⟩
  have hv := Nat.div_pos (Nat.le_of_dvd hx hd) (by decide)
  have ha := positive (Nat.mul_pos (by decide : 0<2) hv)
  apply Nat.dvd_trans _ (tie_at_K (by decide : 1<2) hx hv (by omega) (Nat.div_dvd_of_dvd hd))
  exact (residual_spec ha).mpr (Nat.dvd_trans ((residual_spec ha).mp (Nat.dvd_refl _))
    (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..)))

theorem Peak.tie_cube_descent (h : Peak p q (r*x)) (hz : 27≤r*x) (hc : ¬Nat.Prime (r*x))
    (hr : TieLeast r (r*x)) (hx : 1<x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (ht : (tieOffset r (k+1) 16)^((k+2)*(k+1))<x)
    (he : ¬TieThirdSpike r x (r*x-1) k)
    (hl : ¬TieSurge r x (r*x-1) k) :
    FailedComposite p q (r*x) ∧ Earlier (p*q*(r*x)) := by
  have hr' := hr.1.large
  have hu := Nat.mul_le_mul_right x hr'
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos
    (by have := h.pair.left.large;omega : 0<p) (by have := h.pair.right.large;omega : 0<q))
  apply h.test_descent (by omega) hc
  intro hf
  have hm := h.modulus_square_high hz hs hf hh
  rw [Nat.pow_two] at hm
  obtain ⟨i,hi⟩ := (h.before.tie_spike hr hx (h.high_slot (by omega) hs hf hh).2.1
    (by omega) (by omega) (by omega) hm k).resolve_left he
  obtain ⟨hi,hv,hd,h₁,h₂,e,he⟩ := hi.factor hr' hx ht
  exact hl ⟨i,e,hi,hv,hd,h₁,h₂,he⟩

end A211384Rounding
#print axioms A211384Rounding.TieThirdSpike.large
#print axioms A211384Rounding.Peak.tie_cube_descent
