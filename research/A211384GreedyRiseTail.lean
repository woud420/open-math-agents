import A211384GreedyRiseSquare

/-!
# The inverse bound on the whole tail at every even exponent
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem tail_root {p k : ℕ} (hp : p.Prime) (hp₀ : 6≤p) (hk : 1≤k)
    (hu : Bad ((p^2)^(k+1))) (hm : ¬Earlier ((p^2)^(k+1))) :
    let X := a p
    let Y := a (p-1)
    let A := a (p^2)
    let B := a (p^2-1)
    let g := A-B
    let w := offsets (p^2) (p^2) k
    ∃ l e, 0<l ∧ 1<g ∧ g<Y ∧ A=X*(Y*l+g) ∧ B=Y*(X*l+g) ∧
      w=Y+X*l+e ∧ Y-g<e ∧ Y≤e^2 ∧ g*w ≡ 1 [MOD B] := by
  intro X Y A B g w
  have h₀ : 26≤p^2 := by nlinarith
  have h₁ : p^2<(p^2)^(k+1) := by
    simpa only [pow_one] using Nat.pow_lt_pow_right (by omega : 1<p^2) (by omega : 1<k+1)
  have h₂ := increasing (show p^2-1<p^2 by omega)
  have h₃ : 1<g := by
    by_contra! h
    exact hm ⟨p^2,h₁,by omega,Nat.Prime.not_prime_pow (by decide),by omega,by omega,
      by unfold g A B at h;omega⟩
  have hd : p^2-1∣(p^2)^(k+1)-1 := by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one (p^2) (one_dvd (k+1))
  obtain ⟨l,hl,_,hg,_,_,ha,hb⟩ := gap_shape hp (by omega) hu (dvd_pow_self _ (by omega)) hd
  have h₄ := offset_bound (by omega : 2≤p^2) (by decide : 0<1) (by omega : 0<k+1)
    (by rwa [mul_one]) (by rwa [mul_one])
  rw [show a 1=1 by decide,one_mul,tail_offsets] at h₄
  have h₅ := (h₄.resolve_left (by
    rintro ⟨_,_,h⟩
    unfold g A B at h₃
    omega)).2
  have h₆ := (chain_terms (by omega : 2≤p^2) (by omega : 0<p^2) hu hd
    (show (p^2)^k*p^2∣(p^2)^(k+1) by rw [pow_succ (p^2) k])).1
  change g*w ≡ 1 [MOD B] at h₅
  change B=Y*(X*l+g) at hb
  rw [hb] at h₅
  obtain ⟨e,he,hs,hs'⟩ := inverse_root (OMA.A211384.prime_increment p (by omega) hp)
    h₃ hg hl h₆ h₅
  exact ⟨l,e,hl,h₃,hg,ha,hb,he,hs,hs',by rw [hb];exact h₅⟩

theorem even_root {p k t z : ℕ} (hp : p.Prime) (hp₀ : 6≤p)
    (hk : 1≤k) (hu : Bad (p^(2*(k+1)))) (hm : ¬Earlier (p^(2*(k+1))))
    (ht : 0<t) (hz : z^2≤a (p-1)) (hs : t^k≤a (p-1)+a p+z) :
    a (p^2)*(a (p^2-1)+t)^k≤a (p^(2*(k+1))) := by
  rw [pow_mul] at hu hm ⊢
  obtain ⟨l,e,hl,_,_,_,_,he,_,hs',_⟩ := tail_root hp hp₀ hk hu hm
  have h₀ : z≤e := by nlinarith
  have h₁ := Nat.le_mul_of_pos_right (a p) hl
  have hd : p^2-1∣(p^2)^(k+1)-1 := by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one (p^2) (one_dvd (k+1))
  have h₂ := mean_bound (by nlinarith : 2≤p^2) (by nlinarith : 0<p^2) hu hd
    (show (p^2)^k*p^2∣(p^2)^(k+1) by rw [pow_succ (p^2) k]) ht (by omega)
  rwa [←pow_succ] at h₂

#print axioms tail_root
#print axioms even_root
end A211384Greedy
