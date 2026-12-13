import A211384SplitBound

/-!
# Complete list for the coprime case
-/

namespace A211384Split
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2400000

theorem coprime_cases {p q H : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₅ : 5≤q)
    (he : p+1=2*q) (hv : a (p^2-1)=a (p-1)*(a p*H+1))
    (hh : 0<H) (hF : 33*H≤a (q-1)) (h₀ : (a q).Coprime (a p*H+1)) :
    let F := a (q-1)
    let E := a q
    let Y := a (p-1)
    let V := a p*H+1
    (H=1 ∧ Y=9*E*F ∧ V=(3*F+1)*(3*F+2)) ∨
    (H=2 ∧ Y=6*E*F ∧ V=3*(2*F+1)^2) ∨
    (H=5 ∧ Y=5*E*F ∧ V=(5*F+2)*(5*F+3)) := by
  dsimp only
  obtain ⟨_,u,hd,_,hl,hy,t,ht⟩ := odd_structure hp hq hq₅ he hv h₀
  obtain ⟨hf,hg⟩ := pair_six hp hq hq₅ he
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have h₁ : 0<t := Nat.pos_of_mul_pos_left (show 0<a (q-1)*t by omega)
  have h₂ : a p=t*(a (q-1)+1)*a (q-1)+1 := by
    have h₄ : 3*(u-1)+3=3*u := by omega
    have h₅ := congrArg (a q*·) h₄
    rw [mul_add] at h₅
    rw [hx,←hg]
    nlinarith only [h₅,hy,congrArg (a q*·) ht]
  have h₃ : a (p-1)=t*a q*a (q-1) := by rw [hg];omega
  rcases small_carry h₁ hh hF h₂ (ht.trans (mul_comm ..)) hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr (Or.inr ⟨rfl,h₃,by rw [h₂];ring⟩)
  · exact Or.inr (Or.inl ⟨rfl,h₃,by rw [h₂];ring⟩)
  exact Or.inl ⟨rfl,h₃,by rw [h₂];ring⟩

#print axioms coprime_cases
end A211384Split
