import A211384Track22FiniteShareGap
import A211384Track22FiniteTieFundCover

/-!
# Only the deletions by three and five can suffice together
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieGap.must_cluster (h : TieGap n (2*x) c) (hh : Prior n)
    (hx : 6≤x) (hn : x≤n) (hc : ¬IsPrime x) (hl : ∀ i∈l, Removed 2 x i)
    (ho : l.Pairwise (· > ·)) (hu : a (x-1)<c*residual (Q 2 x) b)
    (hd : Q 2 x∣fee 2 l*b) : TieCluster x l := by
  have hp := q_pos (by decide : 0<2) (by omega : 0<x)
  have ht := (residual_spec hp).mpr hd
  have hv := Nat.le_of_dvd (fee_pos (by decide : 0<2) (by omega : 0<x) hl) ht
  by_contra he
  have := h.binary hh hx hn hc hl ho he
  rw [Nat.mul_comm] at this
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left c hv) this) hu

theorem TieGap.single_loss (h : TieGap n (2*x) c) (hh : Prior n) (hx : 6≤x)
    (hn : x≤n) (hc : ¬IsPrime x) (hu : a (x-1)<c*residual (Q 2 x) b)
    (hd : Removed 2 x d) : 1<residual (Q 2 x) (Q 2 d*b) := by
  have hp := q_pos (by decide : 0<2) (by omega : 0<x)
  have hv := Nat.pos_of_dvd_of_pos (residual_dvd _ (Q 2 d*b)) hp
  apply Nat.lt_of_le_of_ne hv
  intro he
  have hr : Q 2 x∣fee 2 [d]*b := by
    rw [fee_cons,fee_nil,Nat.mul_one]
    have ht := (residual_spec hp).mp (show residual (Q 2 x) (Q 2 d*b)∣1 by rw [←he])
    simpa using ht
  have ht := h.must_cluster hh hx hn hc (l:=[d]) (by simpa) (by simp) hu hr
  simp [TieCluster] at ht
  omega

theorem TieGap.double_loss (h : TieGap n (2*x) c) (hh : Prior n) (hx : 6≤x)
    (hn : x≤n) (hc : ¬IsPrime x) (hu : a (x-1)<c*residual (Q 2 x) b)
    (hd : Removed 2 x d) (hi : Removed 2 x i) (he : i<d)
    (hp : Q 2 x∣Q 2 i*(Q 2 d*b)) : x=3*d ∧ x=5*i := by
  have hl : ∀ u∈[d,i], Removed 2 x u := by simpa using And.intro hd hi
  have hr : Q 2 x∣fee 2 [d,i]*b := by
    rw [fee_cons,fee_cons,fee_nil,Nat.mul_one,Nat.mul_comm (Q 2 d),Nat.mul_assoc]
    exact hp
  have ht := h.must_cluster hh hx hn hc hl (by simpa) hu hr
  simp [TieCluster] at ht
  omega

end A211384Rounding
#print axioms A211384Rounding.TieGap.must_cluster
#print axioms A211384Rounding.TieGap.single_loss
#print axioms A211384Rounding.TieGap.double_loss
