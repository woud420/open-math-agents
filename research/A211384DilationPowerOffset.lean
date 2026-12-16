import A211384DilationPowerExclude

/-!
# Unaligned descent with an outside prime and a shifted prime at the smaller index
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {y p q j r h C : ℕ}

theorem shifted_descent (hu : Bad (y*p)) (hy : 50≤y) (hc : ¬y.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : y<p)
    (hy' : h∣a (y-1)) (hz : h∣a (p-1)) (hn : h∣a (y*p-1))
    (hc' : 0<C) (hv : a y∣C*mult y p)
    (hs : C*mult y p*incrementAt y<a y*(C+h))
    (hq : q.Prime) (hx : a p=q^j)
    (ht : (y-1).Prime ∨ ((y-2).Prime ∧
      ((∃ r k : ℕ, r.Prime ∧ y-1=r^k) ∨
       (∃ r : ℕ, r.Prime ∧ (y=2*r+1 ∨ y=4*r+1 ∨ y=8*r+1 ∨ y=16*r+1)) ∨
       M (y-1) < incrementAt y*(a (y-2)+2)))) :
    Bad y ∧ Earlier (y*p) := by
  have h₀ := (offset_split hu (by omega) hp hp' hy' hz hn hc' hv).resolve_right hs.not_ge
  have h₁ := OMA.A211384.prime_increment p hp hp'
  have h₂ : incrementAt p*incrementAt y=incrementAt y := by
    rw [show incrementAt p=1 by unfold incrementAt;omega,one_mul]
  have h₃ : incrementAt p*incrementAt y*a (y*p)≤a p*a y := by
    rw [h₂,mult_eq y p,←mul_assoc,mul_comm (a p),mul_comm _ (mult y p)]
    exact Nat.mul_le_mul_right _ h₀
  have h₄ := mul_comm p y
  rcases ht with ht|⟨ht,ht'⟩
  · exact power_predecessor_descent (by omega) hc hl.le h₄.le h₃ hq (.inr (.inr ⟨hx,ht⟩))
  have h₅ : incrementAt y≤1 := by
    by_contra! hg
    have h₆ : LightPair p y := ⟨by omega,by omega,by rwa [h₂],by rwa [h₄]⟩
    obtain ⟨_,h₇,h₈⟩ := h₆.prime_reset hl.le (by omega) hg hq hx ht
    rw [h₂] at h₇
    rcases ht' with ⟨r,k,hr,he⟩|⟨r,hr,he⟩|he
    · exact h₈ r k hr he
    · obtain ⟨h₉,h₁₀,h₁₁,h₁₂⟩ := h₆.exclude_tail hl.le hy hg hq hx ht hr
      omega
    exact he.not_ge h₇
  have h₆ := increasing (show y-1<y by omega)
  have h₇ : Bad y := ⟨by omega,hc,by omega,by omega,by unfold incrementAt at h₅;omega⟩
  have h₈ : y<y*p := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1<p by omega) (show 0<y by omega)
  exact ⟨h₇,y,h₈,h₇⟩

end A211384Global
#print axioms A211384Global.shifted_descent
