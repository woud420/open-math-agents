import A211384Track22FiniteCornerRise

/-!
# Repeated sides require overlap or cancellation among the earlier numerators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def RiseCover (p q z b : Nat) (l : Finset Nat) :=
  (∀ i∈l, CornerIndex z i ∧ 1< i) ∧ requirement p q z∣b*debtLCM p q l

variable {l : Finset Nat}

theorem Peak.rise_limit (h : Peak p q z) (hr : RiseCover p q z b l)
    (hb : 0<b) :
    slots p q z<b*riseRepeat p q l*risePaid p q z l := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  have hv : 0<∏ i∈l, lossDiv p q i :=
    Finset.prod_pos fun i hi=>loss_pos (Nat.zero_lt_of_lt hp) (hr.1 i hi).1.1
  have hd : 0<debtLCM p q l := Nat.pos_of_dvd_of_pos
    (Finset.lcm_dvd fun i hi=>Finset.dvd_prod_of_mem _ hi) hv
  have ht := Nat.lt_of_lt_of_le (corner_num_slots hp hq hz).1
    (Nat.le_of_dvd (Nat.mul_pos hb hd) hr.2)
  apply Nat.lt_of_mul_lt_mul_right (a:=cornerNum p q z)
  refine Nat.lt_of_lt_of_le ht ?_
  rw [Nat.mul_assoc (b*_),Nat.mul_comm (risePaid ..),Nat.mul_assoc b]
  exact Nat.mul_le_mul_left _ (h.rise_rows hr.1)

theorem rise_cut_large (_hz : 1<z) (hc : ¬IsPrime z) (hi : PrimeCut z i) : 1< i := by
  have hv := hi.1.1
  have hp := hi.2
  by_contra! he
  rw [show i=1 by omega,Nat.div_one] at hp
  exact hc hp

theorem rise_square_cover (hp : IsPrime p) (hz : 1<z) (hc : ¬IsPrime z)
    (ha : a (p*z)=modulus (p*z)) : RiseCover p p z 1 (primeRows z) := by
  have hz' := Nat.zero_lt_of_lt hz
  constructor
  · intro i hi
    have hv := (prime_rows_iff hz').mp hi
    exact ⟨hv.1,rise_cut_large hz hc hv⟩
  rw [Nat.one_mul]
  apply need_square hp hz hc ha
  intro r x hr _ he
  have hx := Nat.pos_of_mul_pos_left (show 0<r*x by omega)
  have hi : CornerIndex z x :=
    ⟨hx,by rw [he];exact lt_index hr.large hx,by rw [he];exact Nat.dvd_mul_left ..⟩
  exact Finset.dvd_lcm ((prime_rows_iff hz').mpr (prime_cut_of_eq hr he hi))

theorem Peak.rise_square (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hc : ¬Nat.Prime z) :
    slots p p z<riseRepeat p p (primeRows z)*risePaid p p z (primeRows z) := by
  have he := (h.step_resets (by omega) (by omega) hs hf).2.1
  simpa only [Nat.one_mul] using h.rise_limit
    (rise_square_cover h.pair.left h.base (fun hh=>hc (prime_iff.mp hh)) he) (by decide)

end A211384Rounding
#print axioms A211384Rounding.Peak.rise_limit
#print axioms A211384Rounding.rise_square_cover
#print axioms A211384Rounding.Peak.rise_square
