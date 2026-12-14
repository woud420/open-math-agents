import A211384GreedyPenultimate

/-!
# The exceptional divisor must also divide the term two steps earlier plus one
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem double_dvd {p : ℕ} (hp : p.Prime) (hp₀ : 5≤p)
    (hu : Bad (p^2)) (ha : a (p^2)=a p^2) :
    mult 2 (p-1)∣a p+1 := by
  have h₀ := term_dvd (overlap_indices hp hp₀).2.2.1
  have h₁ : a (p^2-1)=a (p-1)*(a p+1) := by
    have h := hu.2.2.2.2
    have h' := OMA.A211384.prime_increment _ (by omega) hp
    rw [ha,h'] at h
    rw [h'];nlinarith only [h]
  rw [h₁,mult_eq 2 (p-1)] at h₀
  exact Nat.dvd_of_mul_dvd_mul_right (pos (p-1) (by omega)) (by
    rw [mul_comm (a p+1)];exact h₀)

theorem nearby {p : ℕ} (hp : p.Prime) (hp₀ : 26≤p)
    (hu : Bad (p^2)) (hm : ¬Earlier (p^2)) (ha : a (p^2)=a p^2)
    (hc : (a (p-2)).Coprime (a p)) (h : a (p-1)<2*a (p-2)) :
    let X := a p
    let Y := a (p-1)
    let U := a (p-2)
    let Z := mult 2 (p-1)
    let g := a ((p-1)^2)-a ((p-1)^2-1)
    a (p*(p-2))=X*U ∧ Z≤X-U ∧
      ((g=Y-U ∧ a ((p-1)^2)=Y*(U+1) ∧ Z∣U+1) ∨
        (Y+(Y-U)≤g ∧ Y*(U+2)≤a ((p-1)^2))) := by
  intro X Y U Z g
  obtain ⟨r,s,_,hs,_,hr,hz,hz',h₁,h₂,h₃,h₄,_⟩ := penultimate hp hp₀ hu hm ha
  have h₅ : missing (a (p-2)) (a p)=U := by rw [missing,hc.gcd_eq_one,Nat.div_one]
  rw [h₅] at h₄
  have h₆ : Y-r=U := by
    obtain ⟨t,ht⟩ := h₄
    have : 0<t := Nat.pos_of_mul_pos_left (show 0<U*t by omega)
    have h' : t<2 := Nat.lt_of_mul_lt_mul_left (show U*t<U*2 by unfold U at *;omega)
    rw [show t=1 by omega,mul_one] at ht
    exact ht
  have h₇ : X=Y+1 := OMA.A211384.prime_increment p (by omega) hp
  have h₈ : U+r=Y := by unfold Y at *;omega
  have h₉ : a ((p-1)^2)=Y*(Y-s+1) := by
    change a ((p-1)^2)+Y*(s-1)=Y^2 at h₁
    have ht : Y-s+1+(s-1)=Y := by unfold Y at *;omega
    suffices a ((p-1)^2)+Y*(s-1)=Y*(Y-s+1)+Y*(s-1) from Nat.add_right_cancel this
    rw [h₁,←mul_add,ht,sq]
  change a (p*(p-2))=X*(Y-r) at h₂
  refine ⟨h₂.trans (by rw [h₆]),by change Z≤r+1 at hz';omega,?_⟩
  change s=r ∧ g=r ∨ s<r ∧ Y+r≤g at h₃
  rcases h₃ with ⟨rfl,hg⟩|⟨hs',hg⟩
  · have h₁₀ := Nat.dvd_sub (double_dvd hp (by omega) hu ha) hz
    change Z∣X+1-(s+1) at h₁₀
    exact .inl ⟨by omega,by rw [h₉,h₆],by rwa [show X+1-(s+1)=U+1 by omega] at h₁₀⟩
  exact .inr ⟨by omega,by rw [h₉];exact Nat.mul_le_mul_left _ (by omega)⟩

#print axioms double_dvd
#print axioms nearby
end A211384Greedy
