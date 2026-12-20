import A211384Track22FiniteTieCubeSpike

/-!
# Grouping all cofactors divisible by three in one reduced quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_gain_cover_three (hx : 0<x) (hp : 0<p) (ha : a x∣d) (ht : 3∣x) :
    let e := residual (a (p*(x/3))) d
    a (p*(x/3))∣e*d ∧ 0<e ∧ e∣Q p (x/3) := by
  have hi := Nat.div_pos (Nat.le_of_dvd hx ht) (by decide)
  have hh := positive (Nat.mul_pos hp hi)
  refine ⟨(residual_spec hh).mp (Nat.dvd_refl _),Nat.pos_of_dvd_of_pos (residual_dvd ..) hh,
    (residual_spec hh).mpr ?_⟩
  rw [←quot]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans (divides (Nat.div_dvd_of_dvd ht)) ha)

theorem tie_gain_avoids_three (hi : i∈tieSupply p x (e*d)) (ha : a (p*(x/3))∣e*d) :
    ¬3∣x/i := by
  intro ht
  have hv := (tie_supply_iff.mp hi).2.2.1
  obtain ⟨k,hk⟩ := ht
  have hh : x=3*(k*i) := by rw [←Nat.mul_assoc,←hk,Nat.div_mul_cancel hv]
  have hu : i∣x/3 := by rw [hh,Nat.mul_div_cancel_left _ (by decide)];exact Nat.dvd_mul_left ..
  exact (tie_supply_iff.mp hi).2.2.2 (Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hu)) ha)

theorem tie_gain_pay_three (hx : 0<x) (hp : TieLeast p (p*x))
    (ha : a x∣d) (ht : 3∣x) (he : e=residual (a (p*(x/3))) d)
    (hu : (e.log2+1)^3*3^4≤y^3)
    (hh : ∀ i∈tieSupply p x d, ((tieIncrement p d i).log2+1)^3*(x/i)^4≤y^3) :
    (e*tieGain p (e*d) (tieSupply p x (e*d)))^125≤(2^y)^117 := by
  let l := tieSupply p x (e*d)
  have hd : d∣e*d := Nat.dvd_mul_left ..
  have hp' := hp.1.large
  have h₁ := tie_gain_cover_three hx (by omega : 0<p) ha ht
  rw [←he] at h₁
  have h₂ := tie_gain_exponent hx (l:=l)
    (fun i hi=>⟨(tie_supply_iff.mp hi).1,(tie_supply_iff.mp hi).2.2.1⟩)
    (tie_supply_order ..) p (e*d)
  obtain ⟨l',ho,hl,ht'⟩ := h₂
  let f := fun r=> (tieIncrement p (e*d) (x/r)).log2+1
  have h₃ : ∀ r∈l', 3<r ∧ ¬2∣r ∧ ¬3∣r ∧ (f r)^3*r^4≤y^3 := by
    intro r hr
    obtain ⟨i,hi,_,he',hh'⟩ := hl _ hr
    obtain ⟨hu,hv,_⟩ := tie_gain_odd hp hi (Nat.dvd_trans ha hd)
    have hn := tie_gain_avoids_three hi h₁.1
    unfold f
    rw [hh',he']
    refine ⟨by omega,hv,hn,?_⟩
    obtain ⟨hi,hv,hu,hh'⟩ := tie_supply_iff.mp hi
    have hv' := hh i (tie_supply_iff.mpr ⟨hi,hv,hu,fun h=>hh' (Nat.dvd_trans h hd)⟩)
    have hm : tieIncrement p (e*d) i∣tieIncrement p d i :=
      (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hi))).mpr
        (Nat.dvd_trans ((residual_spec (positive (Nat.mul_pos (by omega : 0<p) hi))).mp
          (Nat.dvd_refl _)) (Nat.mul_dvd_mul_left _ (Nat.lcm_dvd
          (Nat.dvd_lcm_left ..) (Nat.dvd_trans hd (Nat.dvd_lcm_right ..)))))
    have hl' := five_log_mono (tie_increment_pos (by omega) hi)
      (Nat.le_of_dvd (tie_increment_pos (by omega) hi) hm)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ hl') _)) hv'
  let g := fun r=>if r=3 then e.log2+1 else f r
  have h₄ := tie_cube_odd (l:=3::l') (f:=g) (y:=y)
    (List.forall_mem_cons.mpr ⟨hu,fun r hr=>by
      have hh' := h₃ _ hr
      simpa [g,show r≠3 by omega] using hh'.2.2.2⟩)
    (List.pairwise_cons.mpr ⟨fun r hr=>(h₃ _ hr).1,ho⟩)
    (List.forall_mem_cons.mpr ⟨by decide,fun r hr=>by have := h₃ _ hr;omega⟩)
  have h₅ : l'.map g=l'.map f := List.map_congr_left fun r hr=>by
    have := (h₃ _ hr).1
    exact if_neg (by omega)
  rw [List.map_cons,List.sum_cons,h₅,show g 3=e.log2+1 from rfl] at h₄
  have h₆ : e*tieGain p (e*d) l≤2^(e.log2+1+(l'.map f).sum) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul Nat.lt_log2_self.le ht'
  apply Nat.le_trans (Nat.pow_le_pow_left h₆ _)
  rw [←Nat.pow_mul,←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end A211384Rounding
#print axioms A211384Rounding.tie_gain_cover_three
#print axioms A211384Rounding.tie_gain_avoids_three
#print axioms A211384Rounding.tie_gain_pay_three
