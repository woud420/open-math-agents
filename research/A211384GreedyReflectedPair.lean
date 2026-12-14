import A211384GreedyUpper

/-!
# Large jumps on both sides at offset three
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem reflected_upper {p j D s : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (he : p-1=2*j) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hD : 8≤D) (hy : a (p-1)=(D+1)*(D-2))
    (h₀ : mult 2 (p*j)=D+1) (h₁ : mult 2 (p*j+j)=D)
    (hx : a (p*j)=(D-2)*a p) (hz : a (p*j+j)=(D-1)*a (p-1))
    (hP : a (p+1)=a p+D) (hv : a (p+1)+5≤a (p+s))
    (hs : 3≤s) (hs₁ : Odd s) (hl : s^2<p) :
    a (p+1)+D+3≤a (p+s) := by
  obtain ⟨z,ht,h₄,h₅,h₆⟩ :=
    reflected_divisors hp hp₀ he hu ha (by omega) hy h₀ h₁ hx hz hs hs₁ hl
  have h₂ := OMA.A211384.prime_increment p hp₀ hp
  have h₃ : a p-1=a (p-1) := by omega
  rw [←h₃] at h₅ h₆
  exact upper_reflection hD (show a p=(D+1)*(D-2)+1 by omega) hP hv h₄ h₅ h₆
    ((Nat.dvd_lcm_right ..).trans ht)

theorem reflect_three {p q D : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 32≤q)
    (he : p+1=2*q) (hu : Bad (p^2)) (ha : a (p^2)=a p^2) (hm : ¬Earlier (p^2))
    (hD : D=a q+1 ∨ D+1=3*a q)
    (h₀ : mult 2 (p*(q-1))=D+1) (h₁ : mult 2 (p*(q-1)+(q-1))=D)
    (hx : a (p*(q-1))=(D-2)*a p) (hz : a (p*(q-1)+(q-1))=(D-1)*a (p-1))
    (hg : a (p*(q-1)+(q-1))=a (p*(q-1))+D*(D-2))
    (hp' : a (p+1)=a p+D) :
    D≤a p-a (p-3) ∧ a (p+1)+D+3≤a (p+3) := by
  have hp₀ : 3≤p := by omega
  have hq₁ := hq₀.trans (increasing.id_le q)
  have h₂ := OMA.A211384.prime_increment p hp₀ hp
  have h₃ : 8≤D := by omega
  have h₄ : a (p-1)=(D+1)*(D-2) := by
    rw [hx,hz,h₂] at hg
    have h₅ : D-1=D-2+1 := by omega
    rw [h₅] at hg
    nlinarith only [hg]
  have hj : p-1=2*(q-1) := by omega
  have h₅ : 3^2<p := by omega
  refine ⟨reflected hp hp₀ hj hu ha (by omega) h₄ h₀ h₁ hx hz le_rfl (by decide) h₅,
    reflected_upper hp hp₀ hj hu ha h₃ h₄ h₀ h₁ hx hz hp' ?_ le_rfl (by decide) h₅⟩
  obtain ⟨_,_,_,h₆,h₇,_,h₈,_⟩ := pair_mod hp hq he (by omega)
  have h₉ := reserve_le (by omega : 26≤p+2) (by nlinarith : p+2<p^2) hm
  rw [reserve,if_neg h₆,show p+2-1=p+1 by omega] at h₉
  have h₁₀ : a (p+1)+1=D^2 := by
    rw [hp',h₂,h₄]
    have := congrArg (fun t => (D+1)*t) (show D-2+2=D by omega)
    nlinarith only [this]
  have h₁₁ : 4∣D^2 := by
    obtain ⟨m,hm⟩ : 2∣D := by omega
    rw [hm,mul_pow]; exact dvd_mul_right ..
  have h₁₂ := increasing (show p+2<p+3 by omega)
  omega

#print axioms reflect_three
end A211384Greedy
