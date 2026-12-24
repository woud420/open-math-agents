import A211384Track22RecoverSlowMark

/-!
# Adding both costs over disjoint scaled steps
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem mark_total (u b l : ℕ) (hb : 3 ≤ b) (hl : b ≤ l) :
    ∑ p ∈ Ioc b l, markedFee u p ≤
      a (4*l)-a (4*b)+u*(a ((4*l-1)/3)-a ((4*b-1)/3)) := by
  induction l,hl using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    have hx : Ioc b (l+1) = insert (l+1) (Ioc b l) := by
      ext i
      simp only [mem_Ioc,mem_insert]
      omega
    rw [hx,sum_insert (by simp),markedFee,Nat.add_sub_cancel]
    have ht := term_mono (show 4*b ≤ 4*l by omega)
    have hv := term_mono (show 4*l ≤ 4*(l+1) by omega)
    have hr := term_mono (show (4*b-1)/3 ≤ (4*l-1)/3 by omega)
    have hh := term_mono (show (4*l-1)/3 ≤ (4*(l+1)-1)/3-1 by omega)
    have he := term_mono (show (4*(l+1)-1)/3-1 ≤ (4*(l+1)-1)/3 by omega)
    have hw := Nat.mul_le_mul_left u (show
        (a ((4*l-1)/3)-a ((4*b-1)/3)) +
        (a ((4*(l+1)-1)/3)-a ((4*(l+1)-1)/3-1)) ≤
        a ((4*(l+1)-1)/3)-a ((4*b-1)/3) by omega)
    rw [Nat.mul_add] at hw
    omega

def markSet (b l : ℕ) :=
  (Ioc b l).filter fun p => p.Prime ∧ p%9=7

theorem FirstTie.mark_bill (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 40 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hb : b=(2*z+2)/3)
    (hl : b ≤ l) (ht : 4*l ≤ 3*z) :
    (markSet b l).card * (a b+1) ≤
      a (4*l)-a (4*b)+(Q 3 q-1)*(a ((4*l-1)/3)-a ((4*b-1)/3)) := by
  have hh (p) (hi : p ∈ markSet b l) : a b+1 ≤ markedFee (Q 3 q-1) p := by
    obtain ⟨hi',hm,hc⟩ := mem_filter.mp hi
    obtain ⟨hj,hr⟩ := mem_Ioc.mp hi'
    exact h.slow_marked hp hz hu hd hb hj (by omega) hm hc
  have hv := sum_le_sum hh
  rw [sum_const,smul_eq_mul] at hv
  exact hv.trans ((sum_le_sum_of_subset (filter_subset _ _)).trans
    (mark_total _ _ _ (by omega) hl))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.mark_total
#print axioms A211384Rounding.LastFall.FirstTie.mark_bill
