import A211384Track22FiniteTieSliceOverlap

/-!
# Disjoint deletion intervals cannot supply a large earlier modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieModMinimal.pay (h : TieModMinimal p x b l) (hp : IsPrime p) (hx : 0<x)
    (hb : 0<b) :
    modulus (p*x)≤b^(x.log2+1)*(fee p l*a x) := by
  have hp' := hp.large
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hb)
    (Nat.mul_pos (fee_pos (by omega : 0<p) hx h.deleted) (positive hx)))
  apply tie_chain_top hp hx Nat.lt_log2_self (Nat.dvd_mul_left ..)
  intro i hi he hv hf
  by_contra! hn
  obtain ⟨d,hd,hu⟩ := h.hits _ ⟨hi,he,hv,fun ht=>hf (Nat.dvd_trans ht
    (Nat.dvd_mul_left ..)),hn⟩
  apply hf
  apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hu))
  rw [←quot]
  exact Nat.mul_dvd_mul (fee_dvd hd) (divides (h.deleted d hd).dvd)

theorem TieModMinimal.overlap (h : TieModMinimal p x b l) (hp : TieLeast p (p*x))
    (hx : 0<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hw : 5*(p*x)≤6*w)
    (hn : w<n) (hh : TieGap n (p*x) (c*b^(x.log2+1)))
    (hb : 0<b) (hc : a u*a w<c*modulus (p*x)) :
    ∃ i∈l, ∃ j∈l, j< i ∧ i<p*j := by
  have hp' := hp.1.large
  have hv := Nat.mul_le_mul_right x hp'
  have hw' : p*x≤w^6 := by
    have ht := Nat.mul_le_mul_left w (by omega : 2≤w)
    have hg := Nat.pow_le_pow_right (by omega : 0<w) (by decide : 2≤6)
    rw [Nat.pow_two] at hg
    omega
  by_contra! he
  have ho : l.Pairwise (fun i j=>p*j≤ i ∧ p*x≤p*j*i) := by
    have hs' := h.sorted
    have ht := h.deleted
    clear h
    induction l with
    | nil => exact .nil
    | cons i l ih =>
      obtain ⟨hi,hs'⟩ := List.pairwise_cons.mp hs'
      obtain ⟨hi',ht⟩ := List.forall_mem_cons.mp ht
      apply List.pairwise_cons.mpr
      exact ⟨fun j hj=>⟨he i (.head _) j (.tail _ hj) (hi _ hj),
        tie_gap_pair hx hi' (ht j hj) (hi _ hj)⟩,ih
        (fun d hd j hj=>he d (.tail _ hd) j (.tail _ hj)) hs' ht⟩
  have h₁ := hh.list_bound hp' hn hw' (fun _ hd=>hp.fit hs hx (h.deleted _ hd) hw) ho
  have h₂ := Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left _ (h.pay hp.1 hx hb))
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul
    (term_mono (by omega : x≤u)) h₁)) h₂

end A211384Rounding
#print axioms A211384Rounding.TieModMinimal.pay
#print axioms A211384Rounding.TieModMinimal.overlap
