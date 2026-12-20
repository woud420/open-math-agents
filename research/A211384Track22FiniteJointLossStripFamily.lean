import A211384Track22FiniteJointLossStripUniq

/-!
# Each selected deletion has an exclusive prime power in the residual modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointExclusive (x d r t : Nat) (l : Finset Nat) :=
  IsPrime t ∧ ∃ k,0<k ∧ t^k∣residual (C 3 5 x) d ∧
    t^k∣jointNetDebit x d r ∧ ∀ s∈l,s≠r → ¬t^k∣jointNetDebit x d s

def JointFamily (x d : Nat) (l : Finset Nat) (g : Nat → Nat) :=
  ScalePacket (5*x) 5 58 l ∧ 6<l.card ∧ l⊆rungBand (5*x) 5 ∧
    Set.InjOn g l ∧ ∀ r∈l,JointExclusive x d r (g r) l

theorem joint_family_inj {l : Finset Nat} {g : Nat → Nat}
    (hg : ∀ r∈l,JointExclusive x d r (g r) l) :
    Set.InjOn g l := by
  intro r hr s hs h
  obtain ⟨_,k,_,_,h₁,h₂⟩ := hg r hr
  obtain ⟨_,i,_,_,h₃,h₄⟩ := hg s hs
  rw [h] at h₁ h₂
  by_contra hn
  rcases le_total k i with hh|hh
  · exact h₂ _ hs (Ne.symm hn) (Nat.dvd_trans (Nat.pow_dvd_pow _ hh) h₃)
  exact h₄ _ hr hn (Nat.dvd_trans (Nat.pow_dvd_pow _ hh) h₁)

theorem Prior.joint_family (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (ho : ¬2∣15*x) (hm : a (15*x)=modulus (15*x))
    (hh : a (15*x-1)^2<a (15*x))
    (hr : a (15*x-1)<6*(Q 2 (5*x)*Q 2 (3*x)))
    (hd : 0<d) (hu : d≤a (jointRest x)) :
    ∃ l g,JointFamily x d l g := by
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
  obtain ⟨l,hl,hw,hc'⟩ := h.joint_panel_select hn hx hm hh hr he' hd hu hv
  have hp : ∀ r∈l,∃ t,JointExclusive x d r t l := by
    intro r hr
    obtain ⟨t,k,ht,hk,h₁,h₂,h₃⟩ := hg r (hl hr)
    refine ⟨t,ht,k,hk,h₁,h₂,?_⟩
    intro s hs hn hd'
    exact h₃ (Nat.dvd_trans hd' (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hn,hl hs⟩)))
  choose! g hg using hp
  exact ⟨l,g,hw,hc',Finset.Subset.trans hl he',joint_family_inj hg,hg⟩

end A211384Rounding
#print axioms A211384Rounding.joint_family_inj
#print axioms A211384Rounding.Prior.joint_family
