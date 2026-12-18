import A211384Track21InteriorLast

/-!
# Every factorization of l gives an exact factorization of V

For l=c u with c even, j=u(c k+1) is in the long plateau and c k+1
is odd. The plateau gives the lower bound for F(c)F(u). To bound
it from above, compare F(j) with F(k²).
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

variable {c : ℕ}

private theorem even_plateau (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*d) (ho : ¬2∣l+1) (hs : c*u=l) (hc : 2∣c) :
    mult c d*mult u d=V := by
  obtain ⟨hd,_,g,hg,_⟩ := reduced_width h he ht ho (fun _ _ hh => hh)
  have f := width_start h he
  rw [ht] at f
  have h₀ := g.height
  have hc₀ := Nat.pos_of_mul_pos_right (show 0< c*u by omega)
  have hu₀ := Nat.pos_of_mul_pos_left (show 0< c*u by omega)
  have hu₁ := (Nat.le_mul_of_pos_left u hc₀).trans_eq hs
  have hc₁ : c∣l := ⟨u,hs.symm⟩
  let y := c*(l+1)+1
  have hy₀ : 0< y := Nat.succ_pos _
  have hy₁ : ¬2∣y := by have := dvd_mul_of_dvd_left hc (l+1);unfold y;omega
  have h₁ : y*u=l*(l+1)+u := by unfold y;rw [←hs];ring
  have h₂ : y*u<(l+1)^2 := by rw [h₁];nlinarith
  have h₃ := (interior_plateau h he ht ho hc₁ (show l*(l+1)+1≤y*u by omega) h₂.le).1
  have h₄ : c*(y*u*d)< n := by
    have hb := Nat.mul_le_mul (Nat.le_of_dvd h.size hc₁) (Nat.mul_le_mul_right d h₂.le)
    rw [sq,mul_assoc (l+1),←mul_assoc l] at hb
    exact hb.trans_lt f.top
  rw [mul_assoc y] at h₃ h₄
  have h₅ := mono_product he hc₀ (g.width.trans (Nat.le_mul_of_pos_left d hu₀)) hy₀ (.inr hy₁)
    (by rw [mul_assoc];exact h₄)
  rw [h₃] at h₅
  have h₆ : mult c (u*d)*mult u d=V := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0< d))
    rw [mul_assoc,←mult_eq,←mult_eq,←mul_assoc,hs,mult_eq l,g.low]
  refine le_antisymm ?_ (h₆.symm.trans_le (Nat.mul_le_mul_right _ h₅))
  rw [←mul_assoc y] at h₄
  have h₇ := mono_product he hu₀ g.width hy₀ (.inr hy₁)
    (by rw [mul_comm u y];exact (Nat.le_mul_of_pos_left _ hc₀).trans_lt h₄)
  have h₈ := increasing (Nat.mul_lt_mul_of_pos_right h₂ (show 0< d by omega))
  rw [mul_comm y u,mul_assoc u,mult_eq u,sq,mul_assoc (l+1),mult_eq (l+1),f.high] at h₈
  have h₉ := increasing.monotone (Nat.mul_le_mul_right d (Nat.le_succ (c*(l+1))))
  change a (c*(l+1)*d)≤a (y*d) at h₉
  rw [mul_assoc c,mult_eq c,←ht,←hg c (.inl hc₁),ht] at h₉
  have h₁₀ := (Nat.mul_le_mul h₇ h₉).trans_lt h₈
  rw [←mul_assoc (mult u _),mul_comm (mult u _)] at h₁₀
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h₁₀)

theorem interior_split (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*d) (ho : ¬2∣l+1) (hs : c*u=l) :
    mult c d*mult u d=V := by
  by_cases hc : 2∣c
  · exact even_plateau h he ht ho hs hc
  have hu : 2∣u := (Nat.prime_two.dvd_mul.mp (show 2∣c*u by omega)).resolve_left hc
  rw [mul_comm]
  exact even_plateau h he ht ho ((mul_comm ..).trans hs) hu

end A211384Track20
#print axioms A211384Track20.interior_split
