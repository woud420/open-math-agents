import A211384ScaleOffsetJump

/-!
# A necessary block width when the outside prime is large

For k=r^e with k−1 dividing p−1, the two factors r and k−1
lie on opposite sides of the bad index kp. Thus their terms
are coprime, giving a(r(k−1))≥a(r)a(k−1). When r(k−1)<p
this removes the large-multiplier alternative from offset_jump.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {k p r j : ℕ}

theorem separated_jump (hu : Bad (k*p)) (hk : 26≤k) (hc : ¬k.Prime)
    (hp : 3≤p) (hp' : p.Prime) (he : k-1∣p-1) (hmin : ¬Earlier (k*p))
    (hr : r.Prime) (hr' : 3≤r) (h : k=r^(j+1)) (hl : r*(k-1)<p)
    (hs : mult k p≤a r*a (k-1)+1) :
    mult k p+a (p-1)≤a (k*p)-a (k*(p-1)) := by
  have h₀ : r∣k*p := by
    rw [h,pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have h₁ := factor_predecessor (by omega) hp he
  have h₂ : (a (k*p)).Coprime (a (k*p-1)) := by rw [hu.2.2.2.2];simp
  have h₃ := (h₂.of_dvd_left (term_dvd h₀)).of_dvd_right (term_dvd h₁)
  have h₄ := Nat.le_of_dvd (pos _ (Nat.mul_pos hr.pos (show 0<k-1 by omega)))
    (h₃.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  have h₅ := h₄.trans_lt (increasing hl)
  exact (offset_jump hu hk hc hp hp' he hmin hr hr' h hs).resolve_left (by omega)

theorem separated_descent (hu : Bad (k*p)) (hk : 26≤k) (hc : ¬k.Prime)
    (hp : 3≤p) (hp' : p.Prime) (he : k-1∣p-1)
    (hr : r.Prime) (hr' : 3≤r) (h : k=r^(j+1)) (hl : r*(k-1)<p)
    (hs : mult k p≤a r*a (k-1)+1)
    (hw : window k p≤2*a (k-1)+a (p-1)) : Earlier (k*p) := by
  by_contra hmin
  have h₀ := separated_jump hu hk hc hp hp' he hmin hr hr' h hl hs
  have h₁ := (window_test hp (by omega) hu).2.1
  unfold left at h₁
  have h₂ : 2*a (k-1)<mult k p :=
    lt_of_not_ge (fun h' => hmin (first_descent hu hk hc hp hp' he h').2)
  omega

end A211384Global
#print axioms A211384Global.separated_jump
#print axioms A211384Global.separated_descent
