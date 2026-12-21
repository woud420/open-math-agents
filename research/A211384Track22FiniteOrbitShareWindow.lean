import A211384Track22FiniteOrbitShareWeight
import A211384Track22FiniteOrbitRoundLog

/-!
# A common weighted bound for all indices in the triple window
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitCover (w t k : Nat) :=
  ∀ d, w<d → d≤3*w → ∃ r x, IsPrime r ∧ d=r*x ∧
    (∀ s∈x.primeFactors.erase r, 3≤s) ∧ orbitWeight r x t≤k

theorem Prior.orbit_cover_cost (h : Prior n) (hw : 1<w) (hn : w<n)
    (hc : OrbitCover w t k) (hd : w<d) (he : d≤3*w) :
    ∃ x, 0<x ∧ 2*x≤d ∧ modulus d^t≤a w^k*a x^t := by
  obtain ⟨r,x,hr,hx,ho,hv⟩ := hc d hd he
  subst d
  have hx' := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  exact ⟨x,hx',Nat.mul_le_mul_right _ hr.large,
    le_trans (h.orbit_weight hr hx' hn he ho)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (positive (by omega)) hv))⟩

theorem orbit_power_sum (hw : 1<w) (_ht : 0<t)
    (hl : w≤x) (hx : x≤3*w)
    (hc : ∀ d, w<d → d≤x → modulus d^t≤a w^k)
    (hk : t≤k) : a x^t≤a w^(k+2*t) := by
  have hy := above hw
  have hu' : ∃ u, a w≤u ∧ u^t≤a w^k ∧ ∀ d, w<d → d≤x → modulus d≤u := by
    let f := fun d => if w<d then modulus d else a w
    obtain ⟨j,hj,hf⟩ := Finset.exists_max_image (Finset.Icc w x) f
      (Finset.nonempty_Icc.mpr hl)
    have hh := hf w (Finset.mem_Icc.mpr ⟨le_rfl,hl⟩)
    have h₁ := (Finset.mem_Icc.mp hj).2
    refine ⟨f j,by simpa [f] using hh,?_,?_⟩
    · unfold f
      split
      · exact hc j (by assumption) h₁
      exact Nat.pow_le_pow_right (by omega) hk
    intro d hd he
    have hh := hf d (Finset.mem_Icc.mpr ⟨hd.le,he⟩)
    simpa only [f,if_pos hd] using hh
  obtain ⟨u,ht',ht'',hu⟩ := hu'
  have he := face_window_fee (by omega) hl hu
  have := Nat.mul_le_mul_left (a w) (by omega : 3≤a w)
  have hp := Nat.mul_le_mul_right u (by omega : x-w+1≤a w*a w)
  rw [Nat.succ_mul] at hp
  have hh := Nat.pow_le_pow_left (by omega : a x≤a w*a w*u) t
  rw [←sq,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm] at hh
  rw [Nat.pow_add]
  exact le_trans hh (Nat.mul_le_mul_right _ ht'')

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_cover_cost
#print axioms A211384Rounding.orbit_power_sum
