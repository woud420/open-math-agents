import A211384Odd23Split

namespace A211384Odd23
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

open A211384Tri A211384Odd22
variable {s : ℕ}

/-- The decrease lies in the half product, with both prime factors
coming from the original sides. -/
def Box (p q : ℕ) : Prop :=
  ∃ r s z u v, r.Prime ∧ s.Prime ∧ (r≠2 ∨ s≠2) ∧
    (u=q-1 ∨ u=q+1) ∧ (v=p-1 ∨ (p<27 ∧ v=p-3)) ∧
    r∣v ∧ s∣u ∧ 4∣z ∧ 2*(r*s*z)∣v*u ∧
    mult r (s*z)< mult r z

theorem small_index (hp : 5≤p) (ho : p≤q) (hu : u=q-1 ∨ u=q+1)
    (hv : v=p-1 ∨ (p<27 ∧ v=p-3)) : v*u<p*q := by
  apply lt_of_le_of_lt (Nat.mul_le_mul (show v≤p-1 by omega) (show u≤q+1 by omega))
  rw [Nat.sub_mul,one_mul,mul_add,mul_one]
  have := Nat.le_mul_of_pos_right p (show 0<q by omega)
  omega

theorem box (hp : p.Prime) (hq : q.Prime) (hp' : 5≤p) (ho : p≤q)
    (hd : 2*d-1=p*q) (hm : a d≤M (p*q)+1) (he : ¬Low p q) : Box p q := by
  have hq' : 41≤q := by
    by_contra! hs
    exact (short hp hq hp' ho (by omega) hd).not_ge hm
  obtain ⟨x,y,u,v,hx,hy,hs,hu,hv,h₁,h₂,h₃,h₄⟩ := corners hp hq hp' hq' ho he
  have h₀ := small_index hp' ho hu hv
  have hi := increasing (by omega : x*y*4<d)
  have hc : Cross x y 4 := by
    by_contra he'
    have h₅ := A211384Track20.side_product hx hy (by decide : 0<4) he'
    have := modulus hp hq
    exact h₄.not_ge (h₅.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨r,s,b,c,hr,hq',hb,hc,h⟩ := hc
  have hr₀ := (dvd_mul_right ..).trans hb
  have hs₀ := (dvd_mul_right ..).trans hc
  refine ⟨r,s,4*b*c,u,v,hr,hq',?_,hu,hv,hr₀.trans h₁,hs₀.trans h₂,
    dvd_mul_of_dvd_left (dvd_mul_right ..) _,?_,h⟩
  · rcases hs with hs|hs
    · exact .inl (by rintro rfl;exact hs hr₀)
    exact .inr (by rintro rfl;exact hs hs₀)
  rw [←h₃,show 2*(r*s*(4*b*c))=r*b*(s*c)*8 by ring]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul hb hc) _

theorem Box.decrease (h : Box p q) (hp : 5≤p) (ho : p≤q) (hd : 2*d-1=p*q) :
    Decrease d := by
  obtain ⟨r,s,z,u,v,hr,hs,h₂,hu,hv,_,_,hz,h₀,h₁⟩ := h
  have ht := Nat.mul_pos (show 0<v by omega) (show 0<u by omega)
  have hz' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos h₀ ht))
  have hv' := Nat.le_of_dvd hz' hz
  have := (Nat.le_of_dvd ht h₀).trans_lt (small_index hp ho hu hv)
  exact ⟨r,s,z,hr,hs,h₂,by omega,by omega,h₁⟩

end A211384Odd23
#print axioms A211384Odd23.box
#print axioms A211384Odd23.Box.decrease
