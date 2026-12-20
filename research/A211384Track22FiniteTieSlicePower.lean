import A211384Track22FiniteTieSliceRows

/-!
# A deletion must retain all prime powers supporting every other member
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_row_power (hp : IsPrime p) (hi : i∣x) (hn : ¬p∣x/i)
    (hu : p^k∣x) : p^k∣i := by
  have he := Nat.div_mul_cancel hi
  apply ((hp.coprime_of_not_dvd hn).pow_left k).dvd_of_dvd_mul_left
  rwa [he]

theorem tie_rows_base (hp : IsPrime p) (hx : 0<x) (hd : Removed p x d)
    (hi : i∈tieRows p q x l d) :
    0< i ∧ i∣d ∧ ¬p∣x/i ∧ (∀ k, p^k∣x → p^k∣i) := by
  obtain ⟨hi,hv,hh⟩ := (tie_slice_iff (Nat.pos_of_dvd_of_pos hd.dvd hx)).mp hi
  have ht := Nat.dvd_trans hv hd.dvd
  have hn : ¬p∣x/i := by
    rintro ⟨c,hc⟩
    have hh' : p*i∣x := ⟨c,by rw [Nat.mul_right_comm,←hc,Nat.div_mul_cancel ht]⟩
    exact hh (Nat.dvd_trans (divides hh')
      (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)))
  exact ⟨hi,hv,hn,fun _ hv=>tie_row_power hp ht hn hv⟩

theorem tie_greedy_pos (hp : 0<p) (hl : ∀ i∈l, 0< i) :
    0<tieGreedy p l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
    rw [tieGreedy,List.map_cons,List.prod_cons]
    exact Nat.mul_pos (mul_pos_of_step (Nat.mul_pos hp hi)) (ih hl)

theorem tie_greedy_bound (hl : ∀ i∈l, 0< i)
    (hh : b^l.length<tieGreedy p l) :
    ∃ i∈l, b<multiplier (p*i) := by
  by_contra! he
  apply Nat.not_lt_of_ge _ hh
  clear hh
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    obtain ⟨_,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hi,he⟩ := List.forall_mem_cons.mp he
    rw [tieGreedy,List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ']
    exact Nat.mul_le_mul hi (ih hl he)

end A211384Rounding
#print axioms A211384Rounding.tie_row_power
#print axioms A211384Rounding.tie_rows_base
#print axioms A211384Rounding.tie_greedy_pos
#print axioms A211384Rounding.tie_greedy_bound
