import A211384GreedyRiseRoot

/-!
# The jump to a bad multiple of an aligned prime square
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem rise_square {p k : ℕ} (hp : p.Prime) (hp₀ : 6≤p) (hk : 2≤k)
    (hu : Bad (k*p^2)) (hd : p^2-1∣k*p^2-1) :
    let X := a p
    let Y := a (p-1)
    let A := a (p^2)
    let B := a (p^2-1)
    let g := A-B
    let w := rise k (p^2)
    (Bad (p^2) ∧ Earlier (k*p^2)) ∨
    ∃ l e, 0<l ∧ 1<g ∧ g<Y ∧ A=X*(Y*l+g) ∧ B=Y*(X*l+g) ∧
      w=Y+X*l+e ∧ Y-g<e ∧ Y≤e^2 ∧ g*w ≡ 1 [MOD B] := by
  intro X Y A B g w
  have h₀ : 26≤p^2 := by nlinarith
  have h₁ : p^2<k*p^2 := by nlinarith
  have h₂ := increasing (show p^2-1<p^2 by omega)
  by_cases h : A=B+1
  · have hb : Bad (p^2) :=
      ⟨by omega,Nat.Prime.not_prime_pow (by decide),by omega,by omega,h⟩
    exact .inl ⟨hb,p^2,h₁,hb⟩
  have h₃ : 1<g := by unfold g A B at *;omega
  obtain ⟨l,hl,_,hg,_,_,ha,hb⟩ := gap_shape hp (by omega) hu (dvd_mul_left _ _) hd
  have h₄ : p^2-1∣(k-1)*p^2 := by
    have h' := Nat.dvd_sub hd (dvd_refl (p^2-1))
    rw [Nat.sub_mul,one_mul]
    rwa [show k*p^2-1-(p^2-1)=k*p^2-p^2 by omega] at h'
  have h₅ := rise_residue hk (show 1<p^2 by omega) hu (term_dvd hd) (term_dvd h₄) dvd_rfl
  have h₆ := (rise_facts hk (show 1<p^2 by omega)).1
  change g*w ≡ 1 [MOD B] at h₅
  change B=Y*(X*l+g) at hb
  rw [hb] at h₅
  obtain ⟨e,he,hs,hs'⟩ := inverse_root (OMA.A211384.prime_increment p (by omega) hp)
    h₃ hg hl h₆ h₅
  exact .inr ⟨l,e,hl,h₃,hg,ha,hb,he,hs,hs',by rw [hb];exact h₅⟩

theorem rise_square_descent {p k t : ℕ} (hp : p.Prime) (hp₀ : 6≤p) (hk : 2≤k)
    (hu : Bad (k*p^2)) (hd : p^2-1∣k*p^2-1) (ht : t^2<a (p-1))
    (hs : rise k (p^2)≤a (p-1)+a p+t) : Bad (p^2) ∧ Earlier (k*p^2) := by
  rcases rise_square hp hp₀ hk hu hd with h|⟨l,e,hl,_,_,_,_,he,_,hs',_⟩
  · exact h
  have := Nat.le_mul_of_pos_right (a p) hl
  exact (ht.not_ge (hs'.trans (Nat.pow_le_pow_left (by omega) 2))).elim

#print axioms rise_square
#print axioms rise_square_descent
end A211384Greedy
