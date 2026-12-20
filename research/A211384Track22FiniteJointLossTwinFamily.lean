import A211384Track22FiniteJointLossTwinActive

/-!
# Eight distinct private prime powers and the associated greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointTwinFamily (x d : Nat) (l : Finset Nat) (g : Nat → Nat) :=
  ScalePacket (5*x) 5 213 l ∧ 7<l.card ∧ l⊆rungBand (5*x) 5 ∧
    Set.InjOn g l ∧ ∀ r∈l,JointExclusive x d r (g r) l

theorem Prior.joint_twin_family (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (ho : ¬2∣15*x) (hm : a (15*x)=modulus (15*x))
    (hh : a (15*x-1)^2<a (15*x))
    (ha : a (5*x)*a (3*x)<6*a (6*x))
    (hr : a (2*x)*L 3 5 x<6*a (6*x))
    (hd : 0<d) (hu : d≤a (jointTwinRest x)) :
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
  obtain ⟨l,hl,hw,hc'⟩ := h.joint_twin_select hn hx hm hh ha hr he' hd hu hv
  have hp : ∀ r∈l,∃ t,JointExclusive x d r t l := by
    intro r hr
    obtain ⟨t,k,ht,hk,h₁,h₂,h₃⟩ := hg r (hl hr)
    refine ⟨t,ht,k,hk,h₁,h₂,?_⟩
    intro s hs hn hd'
    exact h₃ (Nat.dvd_trans hd' (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hn,hl hs⟩)))
  choose! g hg using hp
  exact ⟨l,g,hw,hc',Finset.Subset.trans hl he',joint_family_inj hg,hg⟩

def JointTwinLines (x w : Nat) :=
  ∃ l g, JointTwinFamily x (jointExclusion (15*x) w) l g ∧
    ∀ r∈l, ∃ j i,JointPrivate (15*x) r (g r) j l ∧ i∣j ∧ JointLargeStep (15*x) w r (g r) i

theorem JointTwinFamily.lines {l : Finset Nat} {g : Nat → Nat}
    (hl : JointTwinFamily x (jointExclusion (15*x) w) l g) (hx : 0<x) :
    JointTwinLines x w := by
  refine ⟨l,g,hl,?_⟩
  intro r hr
  have h := hl.2.2.2.2 _ hr
  have hh := hl.2.2.1
  obtain ⟨j,hj⟩ := h.private_step hx (Nat.pow_pos (Nat.lcmUpto_pos _)) hh hr
  obtain ⟨i,hi,hg⟩ := h.large_below hx (hh hr) hj
  exact ⟨j,i,hj,hi,hg⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_twin_family
#print axioms A211384Rounding.JointTwinFamily.lines
