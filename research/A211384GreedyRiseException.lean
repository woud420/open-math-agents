import A211384GreedyRiseRigidity

/-!
# A quantitative descent to a square or a single exceptional shape
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


def special (p : ℕ) : Prop := ∃ e, 18∣e ∧ a (p-1)=e^2 ∧
    (a (p^2)-a (p^2-1))+e=a p ∧
    a (p^2)+a p*e=a p*(2*a (p-1)+1) ∧
    a (p^2-1)+a (p-1)*e=a (p-1)*(2*a p)

theorem split_at_square {p l w e : ℕ} (hp : p.Prime) (hp₀ : 41≤p) (hl : 0<l) :
    let X := a p
    let Y := a (p-1)
    let A := a (p^2)
    let B := a (p^2-1)
    let g := A-B
    1<g → g<Y → A=X*(Y*l+g) → B=Y*(X*l+g) → w=Y+X*l+e →
    Y-g<e → g*w ≡ 1 [MOD B] →
    37*X≤(w-(Y+X))^2+1 ∨ (special p ∧ w=2*Y+1+e ∧ Y=e^2) := by
  intro X Y A B g hg hgy ha hb hw hs he
  have hx : X=Y+1 := OMA.A211384.prime_increment p (by omega) hp
  obtain ⟨hy,ht⟩ := rise_modulus hp (by omega)
  change 27∣B at ht
  rw [hb] at he ht
  have hy₀ : 40≤Y := (show 40≤p-1 by omega).trans (increasing.id_le _)
  rcases residual_split hx hg hgy hl he hw hs hy ht hy₀ with h|⟨h₀,h₁,h₂,h₃,h₄⟩
  · exact .inl h
  have h₅ : 2∣B := by
    obtain ⟨r,hr⟩ := hp.odd_of_ne_two (by omega)
    have h₆ : 4∣p^2-1 := by
      refine ⟨r*r+r,?_⟩
      have : p^2=4*(r*r+r)+1 := by rw [hr];ring
      omega
    exact (by decide : 2∣a 4).trans (term_dvd h₆)
  have h₆ : 2∣e := by
    by_contra hn
    have hy' : ¬2∣Y := by rw [h₁];exact fun h => hn (Nat.prime_two.dvd_of_dvd_pow h)
    rw [hb,h₀,mul_one] at h₅
    have := (Nat.prime_two.dvd_mul.mp h₅).resolve_left hy'
    omega
  refine .inr ⟨⟨e,by omega,h₁,by change g+e=X;omega,?_,?_⟩,h₄,h₁⟩
  · change A+X*e=X*(2*Y+1)
    rw [ha,h₀,mul_one,←mul_add,show Y+g+e=2*Y+1 by omega]
  change B+Y*e=Y*(2*X)
  rw [hb,h₀,mul_one,←mul_add,show X+g+e=2*X by omega]

#print axioms split_at_square
end A211384Greedy
