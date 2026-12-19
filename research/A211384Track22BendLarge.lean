import A211384Track22BendFactor
import A211384Track22OffsetKLeast

/-!
# A failed descent under the shared bound requires three simultaneous resets
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem reset_large (ht : 3≤t) (hh : 2*a (t-1)<a t) :
    a t=modulus t := by
  have hp := positive (by omega : 0<t-1)
  have hg := step_le ht
  have hl := Nat.le_of_dvd (positive (by omega : 0<t)) (modulus_dvd ht)
  by_cases he : a t=modulus t
  · exact he
  have := Nat.le_of_dvd (by omega : 0<a t-modulus t)
    (Nat.dvd_sub (modulus_dvd ht) (Nat.dvd_refl _))
  omega

theorem Prior.no_semi_jump (h : Prior n) (ht : 3≤t) (hn : t<n)
    (hh : 27*a (t-1)<a t) (hr : IsPrime r) (hs : IsPrime s) : t≠r*s := by
  intro he
  have hm := reset_large ht (by omega : 2*a (t-1)<a t)
  have hr' := hr.large
  have hs' := hs.large
  by_cases ho : 2∣t
  · have hd : 2∣r ∨ 2∣s := by
      by_cases hv : 2∣r
      · exact Or.inl hv
      exact Or.inr ((twoPrime.coprime_of_not_dvd hv).dvd_of_dvd_mul_left (he ▸ ho))
    have hv := semi_mod hr hs
    rw [←he,←hm] at hv
    rcases hd with hd|hd
    · have := (hr.factors 2 hd).resolve_left (by decide)
      subst r
      rw [show a 2=3 by decide] at hv
      have := term_mono (by omega : s≤t-1)
      omega
    have := (hs.factors 2 hd).resolve_left (by decide)
    subst s
    rw [show a 2=3 by decide] at hv
    have := term_mono (by omega : r≤t-1)
    omega
  have hv := offset_semi h hr hs (by omega : r*s=2*(t/2)+1) (by omega)
  rw [show 2*(t/2)+1=t by omega,←hm] at hv
  have := term_mono (by omega : t/2≤t-1)
  omega

theorem Crossing.triple_reset (h : Crossing p q z)
    (hs : share p q z (a (z-1)+2))
    (hf : (test p q z).fits (proposal a z 1 z)) :
    27*a (z-1)<a z ∧ a z=modulus z ∧
      a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z) := by
  have he : 27*a (z-1)<a z := Nat.lt_of_not_ge fun hh =>
    (h.shared_twentyseven hs hh).1 1 (by decide) hf
  exact ⟨he,reset_large h.hz (by omega),Classical.byContradiction fun hn =>
    (h.one_side hs hn).1 1 (by decide) hf⟩

theorem Crossing.triple_distinct (h : Crossing p q z)
    (hs : share p q z (a (z-1)+2))
    (hf : (test p q z).fits (proposal a z 1 z))
    (hb : StrictBefore (p*q*z)) :
    ThreeDistinct z ∧ ThreeDistinct (p*z) ∧ ThreeDistinct (q*z) := by
  obtain ⟨hh,hm,hu,hv⟩ := h.triple_reset hs hf
  have hz := h.hz
  have hp := h.hp
  have hq := h.hq
  have h₁ := lt_index hp (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [←Nat.mul_assoc] at h₁
  have h₂ := lt_index hq (Nat.mul_pos (by omega : 0<p) (by omega : 0<z))
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at h₂
  have h₃ := lt_index hp (by omega : 0<z)
  have h₄ := lt_index hq (by omega : 0<z)
  obtain ⟨r,s,u,hr,hs',hu',ha,hb',hc,hrd,hsd,hud⟩ :=
    hb.offset_reset_distinct (by omega : 1<z) (by omega) hm
      (fun _ _ => hb.prior.no_semi_jump h.hz (by omega) hh)
  have grow (m : Nat) (hd : z∣m) : ThreeDistinct m :=
    ⟨r,s,u,hr,hs',hu',ha,hb',hc,Nat.dvd_trans hrd hd,Nat.dvd_trans hsd hd,Nat.dvd_trans hud hd⟩
  exact ⟨grow _ (Nat.dvd_refl _),grow _ (Nat.dvd_mul_left ..),grow _ (Nat.dvd_mul_left ..)⟩

end A211384Rounding
#print axioms A211384Rounding.reset_large
#print axioms A211384Rounding.Prior.no_semi_jump
#print axioms A211384Rounding.Crossing.triple_reset
#print axioms A211384Rounding.Crossing.triple_distinct
