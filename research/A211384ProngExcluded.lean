import A211384ProngTwoBoxes

/-!
# Incompatibility of two disjoint crossing intervals
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem two_boxes {p j g t k r i : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j) (ha : a (p^2)=a p^2)
    (hg : 3∣g) (hg₀ : 3≤g)
    (hy : a (p-1)=g*(g+3))
    (hx : a (p*j)=g*a p) (hz : a (p*j+j)=g*((g+2)^2-1))
    (h₀ : mult 2 (p*j)=g+3) (h₁ : mult 2 (p*j+j)=g+2)
    (ht : t.Prime) (hpt : p<t)
    (hl : p*(p-1)≤k*t) (hm : k*t<(k+1)*(t-1)) (hk : 4∣k)
    (ht' : r.Prime) (hpr : p<r)
    (hr : (i+1)*(r-1)<p^2) (hm' : i*r<(i+1)*(r-1)) (hi : 4∣i)
    (hsep : (k+1)*(t-1)≤ i*r) : False := by
  obtain ⟨x,y,hx',hy',_,h₂⟩ := box_drop hp hp₀ hu hj ha hg hg₀ hy hx hz h₀ h₁
    ht hpt hl hm (by omega) hk
  obtain ⟨z,w,hz',hw',h₃,_⟩ := box_drop hp hp₀ hu hj ha hg hg₀ hy hx hz h₀ h₁
    ht' hpr (by omega) hm' hr hi
  have h₄ : y<z := by
    have h₅ : y≠z := by intro he;rw [he] at h₂;omega
    omega
  have h₅ := increasing.monotone (show p*(p-1)≤2*y by omega)
  have h₆ := increasing (show 2*z<p^2 by omega)
  have h₇ := OMA.A211384.prime_increment p hp₀ hp
  have h₈ : a (p*(p-1))+a p=a (p^2) := by
    rw [ha,exact_start hp hp₀ ha,h₇];ring
  obtain ⟨hb,_,_⟩ := half_indices hp₀ hj
  have h₉ : p≤p*j := Nat.le_mul_of_pos_right p (by omega)
  have h₁₀ := increasing (show p<z by omega)
  have h₁₁ := narrow_decrease h₄ (show a (2*z)≤a (2*y)+a z by omega) (by decide) (by omega)
  omega

#print axioms two_boxes
end A211384Prong
