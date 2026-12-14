import A211384GreedyLcm

/-!
# Descent when the reflected terms have a small common divisor
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem offset_descent {p q r k : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 32≤q)
    (he : p+1=2*q) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hr : r.Prime) (hk : a q=r^k) :
    let j := q-1
    let b := p*j
    let D := a (p+1)-a p
    Earlier (p^2) ∨ a b+a j*a p≤a (b+j) ∨
      ((D=a q+1 ∨ D+1=3*a q) ∧ D≤a p-a (p-3) ∧ a (p+1)+D+3≤a (p+3) ∧
        ∀ s, 3≤s → Odd s → s^2<p →
          a (p-s)<(D-2)*(a (p-s)).gcd (a (p+s))) := by
  intro j b D
  by_cases hm : Earlier (p^2)
  · exact .inl hm
  right
  have ht := half_power_descent hp hq hq₀ he hu ha hr hk
  have h₀ := ht.imp_right (fun h => h.resolve_right hm)
  rcases short_shape hp hq hq₀ he hu ha h₀ with ⟨d,hd,hx,hy,h₁,h₂,h₃⟩|h
  · have hp₀ : 3≤p := by omega
    have hq₁ := hq₀.trans (increasing.id_le q)
    have h₄ := OMA.A211384.prime_increment p hp₀ hp
    have h₅ : 8≤d := by omega
    have h₆ : a (p-1)=(d+1)*(d-2) := by
      rw [hx,hy,h₄] at h₃
      have h₇ : d-1=d-2+1 := by omega
      rw [h₇] at h₃
      nlinarith only [h₃]
    have hj : p-1=2*j := by unfold j;omega
    have h₇ : a (p+1)=a p+d := by
      have h₈ : a (p+1)=mult 2 q*a q := by rw [he];exact mult_eq ..
      have h₉ : a (p-1)=mult 2 (q-1)*a (q-1) := by rw [hj];exact mult_eq ..
      have h₁₀ := OMA.A211384.prime_increment q (by omega) hq
      have h₁₁ : d-2+2=d := by omega
      have h₁₂ := congrArg (fun t => (d+1)*t) (show d-2+2=d by omega)
      rcases hd with hd|hd <;> rcases h₀ with ⟨hk',hl'⟩|⟨hk',hl'⟩ <;>
        rw [h₈,h₄,h₉,hk',h₁₀] <;>
        rw [h₉,hk',h₁₀] at h₆ <;>
        nlinarith only [h₆,h₁₂,h₁₀,hd,hq₁,h₁₁,hk',hl',congrArg (fun t => t*a q) hl']
    have h₈ : D=d := by unfold D;omega
    rw [h₈]
    obtain ⟨h₉,h₁₀⟩ := reflect_three hp hq hq₀ he hu ha hm hd h₁ h₂ hx hy h₃ h₇
    refine .inr ⟨hd,h₉,h₁₀,?_⟩
    intro s hs hs₁ hl
    obtain ⟨z,ht',hz,hz',_⟩ := reflected_divisors hp hp₀ hj hu ha (by omega) h₆ h₁ h₂ hx hy hs hs₁ hl
    have hv := increasing (show p+1<p+s by omega)
    exact reflected_gcd (by omega : 5≤d) (by rw [h₄,h₆] : a p=(d+1)*(d-2)+1)
      (by rw [h₄,Nat.add_sub_cancel] : (d-1)*a (p-1)=(d-1)*(a p-1))
      (by omega : a p+d<a (p+s)) ht' (by omega) hz'
  exact .inl h

#print axioms offset_descent
end A211384Greedy
