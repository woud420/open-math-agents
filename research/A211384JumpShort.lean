import A211384JumpLeft

/-!
# Restrictions before a short half interval at an exact square
-/
namespace A211384Jump
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem shape {p q D : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 32≤q)
    (he : p+1=2*q)
    (h : (mult 2 (q-1)=a q+2 ∧ mult 2 q=mult 2 (q-1)) ∨
      (mult 2 (q-1)=9*a q ∧ mult 2 q+6=9*a q))
    (hd : D=a q+1 ∨ D+1=3*a q)
    (hx : a (p*(q-1))=(D-2)*a p) (hy : a (p*(q-1)+(q-1))=(D-1)*a (p-1))
    (hg : a (p*(q-1)+(q-1))=a (p*(q-1))+D*(D-2)) :
    a (p-1)=(D+1)*(D-2) ∧ a (p+1)=(D+1)*(D-1) ∧
      (D=a q+1 → mult 2 (q-1)=a q+2) := by
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ := OMA.A211384.prime_increment q (by omega) hq
  have h₂ := hq₀.trans (increasing.id_le q)
  have h₃ : 5≤D := by omega
  have h₄ : a (p-1)=(D+1)*(D-2) := by
    rw [hx,hy,h₀,show D-1=D-2+1 by omega] at hg
    nlinarith only [hg]
  have h₅ : a (p+1)=mult 2 q*a q := by rw [he];exact mult_eq ..
  have h₆ : a (p-1)=mult 2 (q-1)*a (q-1) := by
    rw [show p-1=2*(q-1) by omega];exact mult_eq ..
  refine ⟨h₄,?_⟩
  have h₇ : D-1=D-2+1 := by omega
  rw [h₅,h₇]
  rw [h₆] at h₄
  rcases h with ⟨hk,hl⟩|⟨hk,hl⟩ <;> rcases hd with hd|hd
  · rw [hl,hk,show D-2+1=a q by omega,hd];exact ⟨by ring,fun _ => rfl⟩
  · rw [hk,h₁] at h₄
    rw [h₁] at hd
    have : D=3*a (q-1)+2 := by omega
    rw [this,Nat.add_sub_cancel] at h₄
    nlinarith only [h₄,show 31≤a (q-1) by omega]
  · rw [hk,h₁] at h₄
    rw [h₁] at hd
    rw [hd,show a (q-1)+1+1-2=a (q-1) by omega] at h₄
    nlinarith only [h₄,show 31≤a (q-1) by omega]
  refine ⟨?_,by omega⟩
  rw [hd,show D-2+1=3*a q-2 by omega]
  have h₉ := congrArg (fun t => t*a q) hl
  have h₁₀ := congrArg (fun t => a q*t) (show 3*a q-2+2=3*a q by omega)
  linarith only [h₉,h₁₀]

theorem short_test {p q r e : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 32≤q)
    (he : p+1=2*q) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hr : r.Prime) (hk : a q=r^e) :
    let j := q-1
    let b := p*j
    let X := a p
    let E := a q
    let D := a (p+1)-X
    let T := missing (a (p-2)) (a q)
    Earlier (p^2) ∨ a b+a j*X≤a (b+j) ∨
      ((D=E+1 ∨ D+1=3*E) ∧ missing (a (p-2)) (a (p+1))+D≤X ∧
       (D=E+1 → T+E+1≤a (p-1) ∧ E+1≤M b ∧
          a ((p-1)*j)+a (p-1)≤a j*a (p-1)) ∧
       (∀ k, k∣j → 0<k →
          let B := mult k p
          let U := mult k (p+1)
          let W := cost (k*p) k
          B∣D-2 ∧ U∣D-2 ∧ a k∣B ∧ a k∣3*U ∧ B≤U ∧
          B*D≤W ∧ (B=U ∨ (B*U≤(U-B)*(D-2) ∧ a k∣3*(U-B) ∧ X*a k≤3*W)))) := by
  intro j b X E D T
  by_cases hm : Earlier (p^2)
  · exact .inl hm
  right
  have ht := half_power_descent hp hq hq₀ he hu ha hr hk
  have h₀ := ht.imp_right (fun h => h.resolve_right hm)
  rcases short_shape hp hq hq₀ he hu ha h₀ with ⟨d,hd,hx,hy,_,_,hg⟩|h
  · have hp₀ : 5≤p := by omega
    have hq₁ := hq₀.trans (increasing.id_le q)
    have h₁ := OMA.A211384.prime_increment p (by omega) hp
    have h₂ : 5≤d := by omega
    obtain ⟨hY,hP,hk'⟩ := shape hp hq hq₀ he h₀ hd hx hy hg
    have h₃ : D=d := by
      unfold D X
      rw [hP,h₁,hY,show d-1=d-2+1 by omega,mul_add,mul_one]
      omega
    rw [h₃]
    refine .inr ⟨hd,by unfold X;rw [h₁];exact (precursor hp hp₀ ha h₂ hY hP).1,?_,
      fun k h h' => divisor_cost hp hp₀ (by omega) h₂ hY hP hx hy h h'⟩
    intro h
    have h₄ := OMA.A211384.prime_increment q (by omega) hq
    change d=a q+1 at h
    rw [show d-2=a (q-1) by omega] at hx
    exact (first_jump hp hq hq₀ he hx (hk' h)).2.resolve_left (fun ht => hm ht.2)
  exact .inl h

#print axioms short_test
end A211384Jump
