import A211384Track22FiniteJointLossPlacePrice

/-!
# The private multipliers survive a varying error cost
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_place_select (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (hm : a (15*x)=modulus (15*x))
    (hh : a (15*x-1)^2<a (15*x))
    (hp : a (5*x)*a (3*x)<c*a (6*x))
    (hr : a (2*x)*L 3 5 x<c*a (6*x))
    {e : Finset Nat} (he : e⊆rungBand (5*x) 5)
    (hd : 0<d) (hu : c^2*d≤36*a (jointTwinRest x))
    (hv : C 3 5 x∣d*(∏ r∈e,jointCharges x r)) :
    JointTwinPanel x e := by
  by_contra! ht
  have h₁ : a (15*x)=C 3 5 x*L 3 5 x := by
    rw [face_pair_mul (by decide) (by decide) (by omega),show 3*(5*x)=15*x by omega,hm]
  have h₂ := h.joint_twin_select_bound hn hx he ht
  have h₃ := Nat.le_of_dvd (Nat.mul_pos hd (Finset.prod_pos fun _ hr=>q_pos
    (by decide) (tie_mass_div (Finset.mem_filter.mp (he hr)).1).1)) hv
  apply Nat.not_lt_of_ge _ (joint_place_forces h₁ hh hp hr)
  rw [←Nat.mul_assoc 36] at h₂
  exact le_trans (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ h₃)
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ hu))) h₂

theorem Prior.joint_place_family (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (ho : ¬2∣15*x) (hm : a (15*x)=modulus (15*x))
    (hh : a (15*x-1)^2<a (15*x))
    (ha : a (5*x)*a (3*x)<c*a (6*x))
    (hr : a (2*x)*L 3 5 x<c*a (6*x))
    (hd : 0<d) (hu : c^2*d≤36*a (jointTwinRest x)) :
    ∃ l g,JointTwinFamily x d l g := by
  have hc : 0<C 3 5 x := Nat.pos_of_mul_pos_right (show
      0<C 3 5 x*L 3 5 x by rw [face_pair_mul (by decide) (by decide) (by omega)];exact modulus_pos _)
  have he : 0<residual (C 3 5 x) d := Nat.pos_of_dvd_of_pos (residual_dvd ..) hc
  obtain ⟨e,he',hf,hg⟩ := joint_uniq_cover he
    (fun _ hr=>Nat.pos_of_dvd_of_pos (residual_dvd ..) (joint_debit_pos hr))
    (joint_net_debit_cover (by omega) ho d)
  have hv : C 3 5 x∣d*(∏ r∈e,jointCharges x r) := by
    rw [Nat.mul_comm]
    apply (residual_spec hc).mp
    apply Nat.dvd_trans hf
    apply Finset.lcm_dvd
    intro r hr
    exact Nat.dvd_trans (residual_dvd ..) (Nat.dvd_trans (joint_debit_dvd (he' hr))
      (Finset.dvd_prod_of_mem _ hr))
  obtain ⟨l,hl,hw,hc'⟩ := h.joint_place_select hn hx hm hh ha hr he' hd hu hv
  have hp : ∀ r∈l,∃ t,JointExclusive x d r t l := by
    intro r hr
    obtain ⟨t,k,ht,hk,h₁,h₂,h₃⟩ := hg r (hl hr)
    refine ⟨t,ht,k,hk,h₁,h₂,?_⟩
    intro s hs hn hd'
    exact h₃ (Nat.dvd_trans hd' (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hn,hl hs⟩)))
  choose! g hg using hp
  exact ⟨l,g,hw,hc',Finset.Subset.trans hl he',joint_family_inj hg,hg⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_place_select
#print axioms A211384Rounding.Prior.joint_place_family
