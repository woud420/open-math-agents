import A211384GreedyRisePrevious

/-!
# A jump obstruction from opposite divisors at a prime square

Write X=a(p), Y=X−1, H=(a(p²−1)/Y−1)/X.  Choose d<e with
p∣d∣p(p−1) and p−1∣e∣p²−1.  Put x=a(d), y=a(e), v=a(p²−1)/y.
The normalized jump v(y−x) equals Y modulo X gcd(Y,vx/X).
At the smallest possible value Y, the full window has width X
and the two endpoint quotients agree.  No power hypothesis on a(p²)
or minimality hypothesis is used.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

private theorem arithmetic {X Y H x y u v : ℕ}
    (hX : X=Y+1) (hY : 0<Y) (hx : 0<x) (hu : 0<u)
    (hd : X∣x) (he : Y∣y) (hxy : x<y)
    (hc : Y∣u*x) (hb : v*y=Y*(X*H+1)) (ht : u*x<v*y) :
    ∃ L, v*(y-x)=Y+X*L ∧ Y.gcd (v*(x/X))∣L ∧
      (L=0 → u=v ∧ v∣Y ∧ v∣H+1 ∧ u*x+Y=v*y) := by
  have h₀ : 0<X := by omega
  have h₁ := Nat.mul_div_cancel' hd
  have h₂ : v∣X*H+1 := by
    apply Nat.dvd_of_mul_dvd_mul_left hY
    rw [←hb,mul_comm Y]
    exact mul_dvd_mul dvd_rfl he
  have h₃ : v.Coprime H := by
    refine Nat.Coprime.of_dvd_left h₂ ?_
    rw [Nat.coprime_comm]
    exact Nat.Coprime.of_dvd_left (dvd_mul_left H X) (by simp)
  have h₄ : v*(x/X)≤Y*H := by
    by_contra! h
    have h' := Nat.mul_le_mul_left X (show Y*H+1≤v*(x/X) by omega)
    rw [mul_add,mul_one,mul_left_comm X v,h₁] at h'
    have hv : 0<v := Nat.pos_of_mul_pos_right (show 0<v*y by omega)
    rw [mul_add,mul_one,mul_left_comm] at hb
    have := Nat.mul_lt_mul_of_pos_left hxy hv
    omega
  let L := Y*H-v*(x/X)
  have h₅ : v*(x/X)+L=Y*H := Nat.add_sub_of_le h₄
  refine ⟨L,?_,Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _)
    (Nat.gcd_dvd_right ..),?_⟩
  · have h₆ := congrArg (fun z => X*z) h₅
    simp only [mul_add,mul_left_comm X v,h₁] at h₆
    rw [mul_add,mul_one,mul_left_comm] at hb
    rw [Nat.mul_sub]
    omega
  intro hz
  rw [hz,add_zero] at h₅
  have h₆ := congrArg (fun z => X*z) h₅
  simp only [mul_left_comm X v,h₁] at h₆
  have h₇ : v*x+Y=v*y := by
    rw [h₆,hb];ring
  have h₈ : v∣Y := h₃.dvd_of_dvd_mul_right (by rw [←h₅];exact dvd_mul_right ..)
  have h₉ : v∣H+1 := by
    rw [hX,add_mul,one_mul,add_assoc] at h₂
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h₈ H)).mp h₂
  obtain ⟨j,hj⟩ := id hc
  have h₁₀ : X∣j := by
    have h : X.Coprime Y := by rw [hX];simp
    exact h.dvd_of_dvd_mul_left (by rw [←hj];exact dvd_mul_of_dvd_right hd _)
  obtain ⟨c,hc'⟩ := h₁₀
  rw [hc'] at hj
  have h₁₁ : H∣c := by
    have h : H*u=v*c := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hY h₀)
      calc
        _ = u*(X*(Y*H)) := by ring
        _ = v*(u*x) := by rw [←h₆];ring
        _ = _ := by rw [hj];ring
    exact h₃.symm.dvd_of_dvd_mul_left (by rw [←h];exact dvd_mul_right ..)
  have h₁₂ : 0<c := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (show 0<Y*(X*c) by
      rw [←hj]
      exact Nat.mul_pos hu hx))
  have h₁₃ : v*x≤u*x := by
    rw [h₆,hj,mul_left_comm X]
    exact Nat.mul_le_mul_left Y (Nat.mul_le_mul_left X (Nat.le_of_dvd h₁₂ h₁₁))
  have h₁₄ : u*x=v*x := by
    have h : Y∣u*x-v*x := Nat.dvd_sub hc (by rw [h₆];exact dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    by_contra! h'
    have := Nat.le_of_dvd (show 0<u*x-v*x by omega) h
    omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hx h₁₄,h₈,h₉,by omega⟩

theorem opposite {p d e : ℕ} (hp : p.Prime) (hp₀ : 3≤p) (hu : Bad (p^2))
    (hd : p∣d) (hD : d∣p*(p-1)) (he : p-1∣e) (hE : e∣p^2-1) (hle : d<e) :
    let X := a p
    let Y := a (p-1)
    let u := a (p*(p-1))/a d
    let v := a (p^2-1)/a e
    ∃ L, v*(a e-a d)=Y+X*L ∧ Y.gcd (v*(a d/X))∣L ∧
      (L=0 → u=v ∧ v∣Y ∧ v∣scale p+1 ∧ a (p*(p-1))+X=a (p^2)) := by
  intro X Y u v
  have h₀ := OMA.A211384.prime_increment p hp₀ hp
  have h₁ := (scale_eq hp hp₀ hu).2
  have h₂ : u*a d=a (p*(p-1)) := Nat.div_mul_cancel (term_dvd hD)
  have h₃ : v*a e=a (p^2-1) := Nat.div_mul_cancel (term_dvd hE)
  have h₄ : 0<u*a d := by rw [h₂];exact pos _ (Nat.mul_pos hp.pos (by omega))
  have h₅ : u*a d<v*a e := by
    rw [h₂,h₃]
    apply increasing
    rw [Nat.mul_sub,mul_one,sq]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega
  obtain ⟨L,hL,hL',h⟩ := arithmetic h₀ (pos _ (by omega)) (Nat.pos_of_mul_pos_left h₄)
    (Nat.pos_of_mul_pos_right h₄) (term_dvd hd) (term_dvd he) (increasing hle)
    (by rw [h₂]; exact term_dvd (dvd_mul_left ..)) (h₃.trans h₁) h₅
  refine ⟨L,hL,hL',fun h' => ?_⟩
  obtain ⟨h₆,h₇,h₈,h₉⟩ := h h'
  rw [h₂,h₃] at h₉
  exact ⟨h₆,h₇,h₈,by change _+a p=_;rw [hu.2.2.2.2];omega⟩

theorem jump_bound {p d e : ℕ} (hp : p.Prime) (hp₀ : 3≤p) (hu : Bad (p^2))
    (hd : p∣d) (hD : d∣p*(p-1)) (he : p-1∣e) (hE : e∣p^2-1) (hle : d<e)
    (hw : a (p*(p-1))+a p≠a (p^2)) :
    let X := a p
    let Y := a (p-1)
    let v := a (p^2-1)/a e
    Y+X*Y.gcd (v*(a d/X))≤v*(a e-a d) := by
  intro X Y v
  obtain ⟨L,hL,hL',h⟩ := opposite hp hp₀ hu hd hD he hE hle
  have h₀ : L≠0 := fun h₀ => hw (h h₀).2.2.2
  rw [show v*(a e-a d)=Y+X*L from hL]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left X
    (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hL')) Y

#print axioms opposite
#print axioms jump_bound
end A211384Prong
