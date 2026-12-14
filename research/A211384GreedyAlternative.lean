import A211384GreedyLocation

/-!
# A uniform alternative at aligned odd prime divisors
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem alternative {n p q K W : ℕ} (hu : Bad n) (hp : p.Prime) (hq : 26≤q)
    (he : p+1=2*q) (hn : p<n) (hd : p∣n) (hm : p-1∣n-1) (hp' : p+1∣n-1)
    (hk : a (p-1)=K*a (q-1)) (hw : a (p+1)=W*a q) :
    let H := height n p
    let G := a q-a (q-1)
    let Q := a (p+1)-a (p-1)
    let P := a (p+1)
    let Y := a (p-1)
    let J := diff (K*Q*H) (W*Q*H+K*(H+1))
    spacing P Y K W ∣ J ∧
      (spacing P Y K W ≤ J ∨
       (n=p^2 ∧ W<K ∧ (K-W)*Q*H=K*(H+1) ∧
         (Earlier n ∨ q.Prime ∨ G=2 ∨ G=3 ∨ G=4 ∨ G=6) ∧
         ∃ S, ratios H S ∧ G^2*Y=S*a q*a (q-1))) := by
  intro H G Q P Y J
  obtain ⟨hh,hv⟩ := aligned_height hu hp (by omega) hn hd hm
  have h₀ := term_dvd hp'
  rw [hv,OMA.A211384.prime_increment p (by omega) hp] at h₀
  have h₁ : Y<P := increasing (by omega)
  refine ⟨spacing_dvd h₁ h₀,?_⟩
  rcases le_or_gt (spacing P Y K W) J with h|h
  · exact .inl h
  have h₂ : K*Q*H=W*Q*H+K*(H+1) := small_spacing (K:=K) (W:=W) h₁ h₀ h
  obtain ⟨h₃,h₄,D,L,hD,hL,h₅,_,h₆,h₇,_,h₈⟩ := aligned hu hp (by omega) he hn hd hm hp' hk hw h
  have h₉ := location hu hp (by omega) hn hd hm hp' (exact_limit hD hL hh h₅).1
  have h₁₀ : W<K := by
    by_contra! h'
    have h₁₁ := Nat.mul_le_mul_left G h'
    change G*K=G*W+L at h₈
    omega
  refine .inr ⟨h₉,h₁₀,by rw [Nat.sub_mul,Nat.sub_mul,h₂,Nat.add_sub_cancel_left],?_,D+L,h₆,h₇⟩
  by_cases h' : q.Prime
  · exact .inr (.inl h')
  have h₁₁ := increasing (show q-1<q by omega)
  have h₁₂ : 0<G := Nat.sub_pos_of_lt h₁₁
  by_cases hu' : G=1
  · unfold G at hu'
    exact .inl ⟨q,by omega,by omega,h',by omega,by omega,by omega⟩
  change G≤6 at h₄
  change G∣12 at h₃
  have h₁₃ : G≠5 := fun h => (by decide : ¬5∣12) (h ▸ h₃)
  exact .inr (.inr (by omega))

#print axioms alternative
end A211384Greedy
