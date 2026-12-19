import A211384Track22JointFiveGap

/-!
# Bounding arbitrary odd multiples of five at a first loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.joint_five_links (hg : AboveTwo) (b : Nat) :
    ∃ w, 0<w ∧ ∀ x, Prior (2*(5*x)) → ¬2∣x → ¬3∣x → JointLow b (5*x) →
      Links 5 x w := by
  obtain ⟨u,hu⟩ := hg.joint_five_ratio b
  obtain ⟨v,hv⟩ := hg.triples.isolated b
  let c := a (5*(u+v+20))
  refine ⟨1+b^3+c*c,by omega,?_⟩
  intro x h ho ht hc d y hd hy hl
  have hp : 0<x := by omega
  have hi := Nat.pos_of_dvd_of_pos hd.dvd hp
  have hm (r) (hr : IsPrime r) (hn : r≠5) (hh : r∣x) : 7≤r := by
    have := hr.large
    have h₁ : ¬2∣r := fun h => ho (Nat.dvd_trans h hh)
    have h₂ : ¬3∣r := fun h => ht (Nat.dvd_trans h hh)
    omega
  by_cases hs : d<u+v+20
  · have hh := bounded_transfer (p:=5) hi (by omega : d≤u+v+20)
    have hm := Nat.mul_le_mul hh hh
    have he := Nat.le_mul_of_pos_right (1+b^3+c*c)
      (q_pos (by decide : 0<5) (by omega : 0<y))
    unfold c at *
    omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right (Q 5 y) (by omega : b^3≤1+b^3+c*c))
  have ha := hc.five hd.dvd (hd.lt hp) ho ht h
  rcases hy with hy|rfl
  · have hb := hc.five hy.dvd (hy.lt hp) ho ht h
    apply h.five_transfer (by omega) (by omega) hb.below (ha.base_low (by omega)) hb.low
    obtain ⟨q,r,t,hq,hr,hn,_,ht',hd',hy',he⟩ := hd.common hy hp hl
    have hh : x=q*(r*t) := by rw [he,hd',Nat.mul_assoc,Nat.mul_comm t r]
    have hh' := hm q hq hn ⟨_,hh⟩
    have hs' : q<r := Nat.lt_of_mul_lt_mul_right (by rwa [←hd',←hy'] : q*t<r*t)
    have hi := Nat.mul_lt_mul_of_pos_right
      (hu x q r t h ho ht hc hq hr hh' hs' hh (by omega)) ht'
    rw [Nat.mul_assoc,Nat.mul_assoc 2,←hd',←hy'] at hi
    by_cases hf : 10*d≤y
    · exact fits_big (by omega) hf
    have hn := hb.below
    have h₅ : 5*d<y+4 := Nat.lt_of_not_ge fun j =>
      hv _ y (5*d) h (by omega) j (by omega) (by omega) (hb.base_low (by omega)) ha.low
    have h₆ : y<5*d+4 := Nat.lt_of_not_ge fun j =>
      hv _ (5*d) y h (by omega) j (by omega) (by omega) ha.low (hb.base_low (by omega))
    exact fits_close (by omega) (by omega) (by omega)
  apply h.joint_five_transfer (by omega) ht hc hd
  obtain ⟨r,hr,hn,he⟩ := hd
  have hh := hm r hr hn ⟨_,he⟩
  rw [he]
  exact fits_product (by omega) hh

theorem AboveTwo.joint_five_all (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ x, Prior (2*(5*x)) → ¬2∣x → ¬3∣x → JointLow b (5*x) →
      a (5*x)≤c*modulus (5*x) → x<w := by
  obtain ⟨D,_,hh⟩ := hg.joint_five_links b
  obtain ⟨u,hu,hv⟩ := hg.five_links b
  obtain ⟨w,hw⟩ := hg.deletion_size fivePrime (by decide) c (D+u) (by omega)
  refine ⟨w,?_⟩
  intro x h ho ht hc hm
  apply hw _ (all_links (by omega) ?_) hm
  intro d hd i j hi hj hl
  by_cases hs : d=x
  · subst d
    exact Nat.le_trans (hh _ h ho ht hc i j hi hj hl) (Nat.mul_le_mul_right _ (by omega))
  have := Nat.le_of_dvd (by omega : 0<x) hd
  exact Nat.le_trans (hv _ _ (hc.five hd (by omega) ho ht h) i j hi hj hl)
    (Nat.mul_le_mul_right _ (by omega))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.joint_five_links
#print axioms A211384Rounding.AboveTwo.joint_five_all
