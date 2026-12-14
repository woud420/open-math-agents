import A211384GreedyDiagonal

/-!
# A large half interval or a drop by exactly one
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem pair_endpoints {p j w D K : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (he : p-1=2*j) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hk : a (p-1)=K*a j) (hw : w=1 ∨ w=3) (hd : D=w*a j+2)
    (hk' : K=w*(D+1)) (h₂ : D%2=0) (hP : a (p+1)=(D+1)*(D-1)) :
    let x := a (p*j)
    let y := a (p*j+j)
    let X := a p
    (x=(D-2)*X ∧ y=(D-1)*a (p-1) ∧ mult 2 (p*j)=D+1 ∧
      mult 2 (p*j+j)=D ∧ y=x+D*(D-2)) ∨ x+a j*X≤y := by
  intro x y X
  obtain ⟨c,d,_,_,hc,hdd,h₀,h₁,_,h₃⟩ := endpoint_factors hp hp₀ he hu ha hk
  have hj : 0<j := by omega
  have h₄ := increasing (show p*j<p*j+j by omega)
  have h₅ : p+1∣p*j+j := ⟨j,by ring⟩
  have h₆ := term_dvd h₅
  rw [hc,hdd,hk] at h₄
  rw [hP,hdd,hk] at h₆
  have h₇ := OMA.A211384.prime_increment p hp₀ hp
  rw [hk] at h₇
  rcases rectangular_split (pos _ hj) hw hd hk' h₇ h₃ h₂ h₀ h₁ h₆ h₄ with ⟨rfl,rfl,h₈,h₉⟩|h
  · have hx : x=(D-2)*X := by rw [hd,Nat.add_sub_cancel];exact hc
    refine .inl ⟨hx,hdd,h₈,h₉,?_⟩
    have h₁₀ : a (p-1)=(D+1)*(D-2) := by rw [hk,hk',hd,Nat.add_sub_cancel];ring
    have h₁₁ : D-1=D-2+1 := by omega
    unfold y
    rw [hx,hdd,h₁₀,h₁₁]
    unfold X
    rw [OMA.A211384.prime_increment p hp₀ hp,h₁₀]
    ring
  right
  unfold x y X
  rwa [hc,hdd,hk]

theorem short_shape {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 32≤q)
    (he : p+1=2*q) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (h : (mult 2 (q-1)=a q+2 ∧ mult 2 q=mult 2 (q-1)) ∨
      (mult 2 (q-1)=9*a q ∧ mult 2 q+6=9*a q)) :
    let j := q-1
    let x := a (p*j)
    let y := a (p*j+j)
    let X := a p
    (∃ D, (D=a q+1 ∨ D+1=3*a q) ∧ x=(D-2)*X ∧ y=(D-1)*a (p-1) ∧
      mult 2 (p*j)=D+1 ∧ mult 2 (p*j+j)=D ∧ y=x+D*(D-2)) ∨ x+a j*X≤y := by
  have h₀ : p-1=2*(q-1) := by omega
  have h₁ : a (p-1)=mult 2 (q-1)*a (q-1) := by rw [h₀];exact mult_eq ..
  have h₂ := OMA.A211384.prime_increment q (by omega) hq
  have h₃ := (pair_mod hp hq he (by omega)).2.2.2.2.2.2.1
  have h₄ : a (p+1)=mult 2 q*a q := by rw [he];exact mult_eq ..
  rcases h with h|h
  · have h₅ : a (p+1)=(a q+1+1)*(a q+1-1) := by rw [h₄,h.2,h.1,Nat.add_sub_cancel]
    exact (pair_endpoints hp (by omega) h₀ hu ha h₁ (w:=1) (.inl rfl) (by omega)
      (by omega) (by omega) h₅).imp_left (fun h' => ⟨_,.inl rfl,h'⟩)
  let D := 3*a (q-1)+2
  have h₅ : a (p+1)=(D+1)*(D-1) := by
    have h₆ : mult 2 q=9*a (q-1)+3 := by omega
    rw [h₄,h₆,h₂,show D-1=3*a (q-1)+1 by unfold D;omega]
    unfold D;ring
  exact (pair_endpoints hp (by omega) h₀ hu ha h₁ (w:=3) (.inr rfl) rfl
      (by omega) (by omega) h₅).imp_left
      (fun h' => ⟨D,.inr (by unfold D;omega),h'⟩)

#print axioms short_shape
end A211384Greedy
