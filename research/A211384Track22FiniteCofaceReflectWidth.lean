import A211384Track22FiniteCofaceReflectPrivate
import A211384Track22FiniteGreedyOriginWidth

/-!
# A lower bound on the number of incomparable surviving multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem reflect_private_wide {g : Nat→Nat} (hL : ReflectFamily p q z u l)
    (hz : 0<z) (hp : 0<q) (hv : ∀ r∈l,ReflectPrivate q z (Nat.lcmUpto b) l r (g r))
    (hc : s<l.card) : OriginWide q z b s := by
  have hh : ∀ r∈l,∀ t∈l,r≠t → ¬g r∣g t := by
    intro r hr t ht hne hd
    exact (hv r hr).2.2.1 t ht hne (Nat.dvd_trans hd (hv t ht).2.1)
  have hi : Set.InjOn g ↑l := by
    intro r hr t ht hg
    exact of_not_not fun hn=>hh r hr t ht hn (by rw [hg])
  refine ⟨l.image g,by rwa [Finset.card_image_of_injOn hi],?_,?_⟩
  · intro i hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨ha,hd,_,hn⟩ := hv r hr
    obtain ⟨hr',he,_⟩ := hL.1 r hr
    refine ⟨⟨ha,lt_of_le_of_lt (Nat.le_of_dvd
      (Nat.div_pos (Nat.le_of_dvd hz he) (by omega)) hd) (Nat.div_lt_self hz hr'),
      Nat.dvd_trans hd (Nat.div_dvd_of_dvd he)⟩,?_,fun h=>hn (origin_piece_zero hp ha h _)⟩
    by_contra! ht
    apply hn
    apply Nat.dvd_trans (Nat.gcd_dvd_right ..)
    exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨mul_pos_of_step (Nat.mul_pos hp ha),ht⟩)
  intro i hi j hj hne
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
  exact hh r hr t ht (fun he=>hne (congrArg g he))

theorem Peak.reflect_width_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hL : ReflectFamily p q z u l) (hn : z≤2^n)
    (he : (Nat.lcmUpto b)^n≤a (z-1)^k)
    (hw : 0<k) (hu : 2^(k+l.card)≤u+1) (hl : s<l.card)
    (ht : ¬OriginWide q z b s) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hv := fun r (hr : r∈l)=>h.reflect_private hz hs hf hh hL hr hn
    (Nat.lcmUpto_pos b) he hw hu
  choose! g hg using hv
  exact ht (reflect_private_wide hL (by omega) (Nat.zero_lt_of_lt h.pair.right.large) hg hl)

end A211384Rounding
#print axioms A211384Rounding.reflect_private_wide
#print axioms A211384Rounding.Peak.reflect_width_descent
