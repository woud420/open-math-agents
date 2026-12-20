import A211384Track22CofaceFive
import A211384Track22FiniteCofaceTrimInner

/-!
# Using only multipliers retaining the full power of two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem trim_term (hp : 0<p) (hr : 0<r) (hx : 0<x) :
    faceTrim p (r*x) x*a (p*x)=Q p (r*x)*(G p r x*a x) := by
  have hz := Nat.mul_pos hr hx
  rw [←quot p x,←face_trim_mul hp hz (Nat.dvd_mul_left x r),Nat.mul_assoc,
    ←Nat.mul_assoc (cofaceFree ..),coface_free_eq hp hx,G,residual_mul]

theorem trim_price (hp : 0<p) (hr : 0<r) (hx : 0<x)
    (he : a (p*(r*x))=modulus (p*(r*x))) :
    b*K p (r*x)≤a (p*x) ↔ b*faceTrim p (r*x) x≤G p r x*a x := by
  have hz := Nat.mul_pos hr hx
  have ht := face_trim_pos (p:=p) hp hz (Nat.dvd_mul_left x r)
  have hh : K p (r*x)=Q p (r*x) := by rw [K,Q,he]
  rw [hh,←mul_le_mul_iff_right₀ ht,Nat.mul_left_comm (faceTrim ..),
    trim_term hp hr hx,Nat.mul_comm (faceTrim ..) (Q ..),Nat.mul_left_comm b,mul_le_mul_iff_right₀ (q_pos hp hz)]

def TrimBinary (p z : Nat) :=
  ∃ x, 1<x ∧ z=2*x ∧ 2≤multiplier (p*x) ∧
    ((14*trimFuel p z x≤G p 2 x*a x ∧
        ∃ u, 0<u ∧ ¬2∣u ∧ u<p ∧ p≤2*u ∧ u∣p*x-1) ∨
      (5≤p ∧ 7*2^(p-2)*trimFuel p z x≤G p 2 x*a x ∧
        ∀ d, backPoint p x<d → d<p*x → a d≤2*a (d-1)))

theorem TrimBinary.short (ht : TrimBinary p z) (h : Prior n) (hp : IsPrime p)
    (hn : p*z≤n) (he : a (p*z)=modulus (p*z)) : ¬TallJump p z := by
  obtain ⟨x,hx,rfl,hm,hh⟩ := ht
  intro ha
  have hp' := Nat.zero_lt_of_lt hp.large
  have hx' := Nat.zero_lt_of_lt hx
  have hv := Nat.le_of_dvd (trim_fuel_pos hp')
    (trim_fuel_div hp (show 0<2*x by omega) (Nat.dvd_mul_left x 2) he)
  have ht (b : Nat) (hb : b*trimFuel p (2*x) x≤G p 2 x*a x) : b*K p (2*x)≤a (p*x) :=
    (trim_price hp' (by decide : 0<2) hx' he).mpr (Nat.le_trans (Nat.mul_le_mul_left _ hv) hb)
  rcases hh with ⟨hb,u,hu,ho,hl,h₁,h₂⟩|⟨hl,hb,hd⟩
  · exact Nat.not_le_of_lt (h.tall_front_limit hp hx hn ha hm hu ho hl h₁ h₂) (ht _ hb)
  obtain ⟨d,h₁,h₂,h₃,_⟩ := h.tall_inner_jump hp hl hx hn ha hm (ht _ hb)
  exact Nat.not_le_of_lt h₃ (hd d h₁ h₂)

end A211384Rounding
#print axioms A211384Rounding.trim_term
#print axioms A211384Rounding.trim_price
#print axioms A211384Rounding.TrimBinary.short
