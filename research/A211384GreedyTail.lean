import A211384GreedyRightTail

/-!
# Descent via a forced large modulus after every prime in the half interval
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem tail_descent {p q r k : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 32≤q)
    (he : p+1=2*q) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hr : r.Prime) (hk : a q=r^k) :
    let j := q-1
    let b := p*j
    Earlier (p^2) ∨ a b+a j*a p≤a (b+j) ∨
      ∃ D n, (D=a q+1 ∨ D+1=3*a q) ∧ b<n ∧ n≤b+j ∧
        mult 2 (n-1)=D+1 ∧ (D-2)^2≤a n-a (n-1) ∧ (D-2)^2≤M n ∧
        a (n-1)≤a b+(D-2) ∧ a (b+j)≤a n+(D-2) ∧
        ∀ t, n≤t → t≤b+j → mult 2 t=D ∧ 3∣a t ∧ ¬t.Prime := by
  intro j b
  by_cases hm : Earlier (p^2)
  · exact .inl hm
  right
  have ht := half_power_descent hp hq hq₀ he hu ha hr hk
  have h₀ := ht.imp_right (fun h => h.resolve_right hm)
  rcases short_shape hp hq hq₀ he hu ha h₀ with ⟨D,hD,hx,hy,h₁,h₂,h₃⟩|h
  · have hp₀ : 3≤p := by omega
    have hq₁ := hq₀.trans (increasing.id_le q)
    have h₄ := OMA.A211384.prime_increment p hp₀ hp
    have h₅ : 3≤D := by omega
    have h₆ : a (p-1)=(D+1)*(D-2) := by
      rw [hx,hy,h₄] at h₃
      have h₇ : D-1=D-2+1 := by omega
      rw [h₇] at h₃
      nlinarith only [h₃]
    have hj : p-1=2*j := by unfold j;omega
    obtain ⟨n,hn,hn',h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩ := point hp hp₀ hj hu ha h₅ h₆ h₁ h₂ h₃
    obtain ⟨hb,hb',_⟩ := half_indices hp₀ hj
    have h₁₄ : a (p^2-1)=a (p-1)*(a p+1) := by
      have h := hu.2.2.2.2
      rw [ha,h₄] at h
      rw [h₄];nlinarith only [h]
    have h₁₅ := (square_data hp hq (by omega) he hu ha).1
    exact .inr ⟨D,n,hD,hn,hn',h₈,h₁₀,h₁₁,h₁₂,h₁₃,
      post_drop hp₀ h₅ (by omega) hb hb' (exact_start hp hp₀ ha) h₁₄ h₁ h₂ hn h₉⟩
  exact .inl h

#print axioms tail_descent
end A211384Greedy
