import A211384Track22FiniteTieFreeOrigin

/-!
# Any sparse set of deletions pays for the earlier modulus and its shared allowance
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieFree.exact (h : TieFree p x b c l) :
    TieTrimCover p x b c l :=
  fun i hi he hv=>Nat.dvd_trans (h.ready i hi he hv) (Nat.lcm_dvd_mul ..)

theorem TieFree.pay (h : TieFree p x b c l) (hp : IsPrime p) (hx : 0<x)
    (hb : 0<b) (hc : 0<c) :
    modulus (p*x)≤c*b^(x.log2+1)*(fee p l*a x) := by
  have hp' := hp.large
  have hd : tieJoin (tieLayer p x b) l∣fee p l := by
    apply (tie_join_dvd _).mpr
    intro d hd
    have hv := h.deleted _ hd
    have hi := Nat.pos_of_dvd_of_pos hv.dvd hx
    apply Nat.dvd_trans (tie_layer_dvd (by omega) hi)
    apply Nat.dvd_trans _ (fee_dvd hd)
    apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hi))).mpr
    rw [←quot]
    exact Nat.mul_dvd_mul_left _ (divides hv.dvd)
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hc (Nat.pow_pos hb))
    (Nat.mul_pos (fee_pos (by omega : 0<p) hx h.deleted) (positive hx)))
  rw [←Nat.mul_assoc]
  apply tie_fund_mod hp hx (Nat.dvd_mul_left ..)
  intro i hi he hv
  have ht := (residual_spec (tie_at_pos (by omega : 0<p) hi)).mp (h.exact _ hi he hv)
  rw [Nat.mul_comm] at ht

  apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hi))).mp
  rw [Nat.mul_comm c,Nat.mul_assoc]
  exact Nat.dvd_trans ht (Nat.mul_dvd_mul
    (Nat.pow_dvd_pow b (Nat.succ_le_succ (five_log_mono hi he.le))) (Nat.mul_dvd_mul_left _ hd))

theorem TieFree.unrestricted (h : TieFree p x b c l) (hp : TieLeast p (p*x))
    (hx : 0<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hw : 5*(p*x)≤6*w)
    (hn : w<n) (hh : Prior n) (hg : TieGap n (p*x) (k*(c*b^(x.log2+1))))
    (hb : 0<b) (hc' : 0<c) (hc : a u*a w<k*modulus (p*x)) :
    TieThird p l := by
  have hp' := hp.1.large
  have hv := Nat.mul_le_mul_right x hp'
  have hw' : p*x≤w^6 := by
    have ht := Nat.mul_le_mul_left w (by omega : 2≤w)
    have hk := Nat.pow_le_pow_right (by omega : 0<w) (by decide : 2≤6)
    rw [Nat.pow_two] at hk
    omega
  by_contra! he
  have ho := tie_remove_order hx h.sorted h.deleted
  have ht := fun d hd=>hp.fit hs hx (h.deleted d hd) hw
  have h₁ : ∀ i∈l, p*i≤w := fun d hd=>(ht d hd).2.1
  have h₂ : TieSparse p l := fun d hd i hi j hj hv hu hh=>
    Nat.le_of_not_lt (fun he'=>he ⟨d,hd,i,hi,j,hj,hv,hu,hh,he'⟩)
  have h₃ : ∀ i∈l, ∀ j∈l, j< i → i<p*j → a x*(Q p i*(Q p j*a j))≤a u*a w := by
    intro i hi j hj hv _
    exact hh.tie_pair_both hp hx (h.deleted i hi) (h.deleted j hj) hv hu hw hn
  have h₄ := hg.both hh hp.1 hn hw' (fun d hd=>⟨(ht d hd).1,(ht d hd).2.2⟩)
    ho h₂ h₁ h₃ (by omega)
  have h₅ := Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left _ (h.pay hp.1 hx hb hc'))
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h₄) h₅

end A211384Rounding
#print axioms A211384Rounding.TieFree.exact
#print axioms A211384Rounding.TieFree.pay
#print axioms A211384Rounding.TieFree.unrestricted
