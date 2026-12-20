import A211384Track22FiniteTieSliceGap

/-!
# Polynomially weighted quotient products over disjoint deletion intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieGap.single (h : TieGap n d c) (hp : 1<p) (hi : p≤ i)
    (hw : w<n) (hv : p*i≤w) (hh : d≤p*i*w) :
    Q p i*c≤a w := by
  have ht := lt_index hp (by omega : 0< i)
  rcases h.pay hw (by omega) (by omega) hi hh with hh|hh
  · exact Nat.le_trans (Nat.mul_le_mul_left _ hh) (by rw [quot];exact term_mono hv)
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_le_self ..)) hh

theorem TieGap.list_bound (h : TieGap n d c) (hp : 1<p)
    (hw : w<n) (hd : d≤w^6)
    (hl : ∀ i∈l, p≤ i ∧ p*i≤w ∧ d≤p*i*w)
    (ho : l.Pairwise (fun i j=>p*j≤ i ∧ d≤p*j*i)) :
    fee p l*c≤a w := by
  induction l generalizing w with
  | nil => rw [fee_nil,Nat.one_mul];exact h.1 w hw hd
  | cons i l ih =>
    obtain ⟨⟨hi,hv,hh⟩,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨he,ho⟩ := List.pairwise_cons.mp ho
    cases l with
    | nil =>
      rw [fee_cons,fee_nil,Nat.mul_one]
      exact h.single hp hi hw hv hh
    | cons j l =>
      have ht := lt_index hp (by omega : 0< i)
      have hj := he j (.head _)
      have hh' : d≤ i^6 := Nat.le_trans hj.2 (Nat.le_trans
        (Nat.mul_le_mul_right _ hj.1)
        (by rw [←Nat.pow_two];exact Nat.pow_le_pow_right (by omega) (by decide)))
      have hu := ih (by omega : i<n) hh'
        (fun j hj=>⟨(hl j hj).1,he j hj⟩) ho
      rw [fee_cons,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ hu) (by rw [quot];exact term_mono hv)

theorem tie_gap_pair (hx : 0<x) (hi : Removed p x i) (hj : Removed p x j)
    (hh : j< i) : p*x≤p*j*i := by
  obtain ⟨r,s,t,_,_,_,_,ht,_,he,he'⟩ := hj.common hi hx hh
  rw [he',←Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by rw [he];exact Nat.le_mul_of_pos_right _ ht)

end A211384Rounding
#print axioms A211384Rounding.TieGap.single
#print axioms A211384Rounding.TieGap.list_bound
#print axioms A211384Rounding.tie_gap_pair
