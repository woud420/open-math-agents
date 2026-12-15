import A211384ScaleSteps

/-!
# A single weighted bound forces constant quotients throughout
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

theorem steady {k b e v : ℕ} (hk : 0<k) (hb : 0<b) (hbe : b≤e)
    (h : a (k*e)≤a (k*b)+a b)
    (hl : mult k b=v) (hr : mult k e=v) :
    ∀ t, b≤t → t≤e → mult k t=v := by
  intro t ht ht'
  rcases ht.eq_or_lt with rfl|ht
  · exact hl
  rcases ht'.eq_or_lt with rfl|ht'
  · exact hr
  have h₀ := increasing.monotone (Nat.mul_le_mul_left k ht.le)
  have h₁ := increasing.monotone (Nat.mul_le_mul_left k ht'.le)
  have h₂ := increasing ht
  have h₃ := increasing ht'
  by_contra hn
  have h₄ := signed_change hb ht hk (by omega) (hl ▸ Ne.symm hn)
  have h₅ := signed_change (by omega) ht' hk (by omega) (hr ▸ hn)
  omega

theorem flat (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q c H R F : ℕ,
      0<R → (2*q*R)^1601≤p → p-1=q*c → 0<H →
      a (p^2-1)=a (p-1)*(a p*H+1) → 0<F → F≤a p → F*a p≤a (c*p) →
      a (p^2-1)≤a (p*(p-1))+p^D*a p →
      a (p^2-1)≤a (p*(p-1))+a (c*p) →
      H*(a (c*(p+1))-a (c*p))≤R*F^2 →
      ∀ t, c*p≤t → t≤c*(p+1) → mult q t=mult q (c*(p+1)) := by
  filter_upwards [drop_count (D+1),eventually_ge_atTop 3]
    with p hh hp q c H R F hr hq hc hH ha hF hF' hx ht ht' hs
  have h₀ : 0<q*c := by omega
  have h₁ := Nat.pos_of_mul_pos_left h₀
  have h₂ := Nat.pos_of_mul_pos_right h₀
  have hb : 0<c*p := Nat.mul_pos h₁ (by omega)
  have he : c*p<c*(p+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self p) h₁
  have he' : q*(c*(p+1))=p^2-1 := by
    rw [←mul_assoc,←hc,mul_comm]
    simpa using (Nat.pow_two_sub_pow_two p 1).symm
  have hb' : q*(c*p)=p*(p-1) := by rw [←mul_assoc,←hc,mul_comm]
  have h₃ : a (q*(c*(p+1)))≤a (q*(c*p))+a (c*p) := by rwa [he',hb']
  apply steady h₂ hb he.le h₃ _ rfl
  by_contra hn
  have h₄ := signed_change hb he h₂ (h₃.trans (Nat.add_le_add_left (increasing he).le _)) hn
  obtain ⟨h₅,h₆⟩ := mass hp hb he h₂ he' hH ha h₄ hF hx hs
  have h₇ : R≤p :=
    (Nat.le_mul_of_pos_left _ (show 0<2*q by omega)).trans
      ((Nat.le_self_pow (by decide : 1601≠0) _).trans hq)
  have h₈ : a (c*(p+1))≤(p^(D+1)*a p)^2 := by
    rw [mul_pow,sq (a p)]
    exact h₆.le.trans (Nat.mul_le_mul (h₇.trans (Nat.le_self_pow (by omega : D+1≠0) _
      |>.trans (Nat.le_self_pow (by decide : 2≠0) _))) (Nat.mul_le_mul_right _ hF'))
  have h₉ := hh q c R hr hq hc (ht.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0<p) (Nat.le_succ D))) _)) h₈
  omega

end A211384Scale
#print axioms A211384Scale.steady
#print axioms A211384Scale.flat
