import A211384Track22FiniteGreedyOriginGrid

/-!
# Every nontrivial common bill on the grid survives at a near deletion in both coordinates
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_layer_near (hp : 0<p) (hz : 0<z) (hs : z.primeFactors.card≤s)
    (hi : i∈originLayer z (originRadius p s)) : z/i<originRadius p (s*s) := by
  have hh : originRadius p s^s=originRadius p (s*s) := by
    unfold originRadius
    rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
    have : 4*s*(2*s)=4*(s*s)*2 := by ring
    rw [this]
  rw [←hh]
  exact origin_layer_cap hz hs (Nat.pow_pos (Nat.pow_pos (by omega))) hi

theorem origin_layer_bill (hp : 0<p) (hz : 0<z) (hs : z.primeFactors.card≤s)
    (hi : i∈originLayer z (originRadius p s)) (hx : 1<x)
    (hd : x∣originExtra p z (originCancel p q z c) b i) :
    OriginSideBill p q z c b (s*s) i x := by
  have hi' := origin_layer_row hz hi
  refine ⟨hi',origin_layer_near hp hz hs hi,?_,
    Nat.dvd_trans hd (origin_extra_source hp hi'.1 _ _ _).2,
    fun _ hr=>Nat.dvd_trans hd (origin_extra_charge hp hi' hr _ _)⟩
  intro hh
  have he : p*i∣z := by
    simpa only [hi'.complement.2.2] using Nat.mul_dvd_mul_right hh i
  have hv : x∣1 := Nat.dvd_trans hd (Nat.dvd_trans (residual_dvd ..)
    (origin_piece_zero hp hi'.1 (Nat.dvd_mul_right_of_dvd (divides he) _) 1))
  exact Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) hv) hx

def OriginGridPair (p q z c b s : Nat) :=
  ∃ i j x, a (z-1)<x^originGridPower p q s ∧
    OriginSideBill p q z c b (s*s) i x ∧ OriginSideBill q p z c b (s*s) j x ∧
    x∣residual (requirement p q z) (c*b) ∧
    ∀ u,CornerIndex z u → i∣u → j∣u → x∣residual (lossDiv p q u) (c*b)

theorem Peak.origin_grid_pair (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hn : ¬Nat.Prime z)
    (hc : 0<c) (hb : 0<b) (he : (2*(b^(2*z.log2-1)*c))^4≤a (z-1))
    (ho : z.primeFactors.card≤s) : OriginGridPair p q z c b s := by
  obtain ⟨⟨i,j⟩,hw,hx⟩ := h.origin_grid_single hz hs hf hh hn hc hb he ho
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  have hx' := origin_factor_large (positive (by omega)) hx
  obtain ⟨hi,hj⟩ := origin_grid_row hz' hw
  obtain ⟨hi',hj'⟩ := Finset.mem_product.mp hw
  refine ⟨i,j,_,hx,
    origin_layer_bill (by omega) hz' ho hi' hx' (origin_cell_side hp (by omega)
      hz' hi hj (Nat.dvd_mul_right ..) _),origin_layer_bill (by omega) hz' ho hj' hx' ?_,
    origin_cell_top hp (by omega) hz' hi hj (Nat.dvd_mul_right ..) _,
    fun _ hm hi₁ hj₁=>origin_cell_old (by omega) (by omega) hi.1 hj.1 hm hi₁ hj₁
      (Nat.dvd_mul_right ..) _⟩
  rw [origin_cell_swap]
  exact origin_cell_side hq (by omega) hz' hj hi (Nat.dvd_mul_right ..) _

theorem Peak.origin_grid_descent (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hn : ¬Nat.Prime z)
    (hc : 0<c) (he : (2*c)^4≤a (z-1)) (ho : z.primeFactors.card≤s)
    (hv : ¬OriginGridPair p q z c 1 s) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hn (fun hf=>hv
    (h.origin_grid_pair hz hs hf hh hn hc (by decide) (by simpa using he) ho))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_grid_descent
