import A211384Track22BendMeet

/-!
# An earlier cofactor witnessing a forced failure or a loss of divisibility
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Peak.common_failure (h : Peak p q z) (hz : 3≤z) (hc : ¬IsPrime z)
    (hs : share p q z (a (z-1)+2)) (hb : 1<b)
    (ha : CommonCap p z b ∨ CommonCap q z b) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  apply (h.crossing hz).one_side hs
  rintro ⟨hp,hq⟩
  rcases ha with hh|hh
  · have := reset_cap h.pair.left h.base hc hp hh
    omega
  have := reset_cap h.pair.right h.base hc hq hh
  omega

theorem Peak.escape (h : Peak p q z) (hz : 3≤z) (hc : ¬IsPrime z)
    (hs : share p q z (a (z-1)+2))
    (hf : (test p q z).fits (proposal a z 1 z))
    (ht : IsPrime t) (hd : t∣G p q z) :
    ∃ r x, IsPrime r ∧ r≠p ∧ z=r*x ∧ 1<x ∧ ¬t∣H p r x ∧
      t∣deleted p r x ∧ G p r x≤H p r x ∧ Q p (q*x)≤Q p z := by
  obtain ⟨_,_,hp,_⟩ := (h.crossing hz).triple_reset hs hf
  have hv := Nat.dvd_trans hd (Nat.gcd_dvd_left ..)
  obtain ⟨r,x,hr,hl,he,hx,hh⟩ := reset_escape h.pair.left h.base hc hp ht.large hv
  subst z
  have hu := h.pair.left.large
  have hn := lt_index h.pair.right.large
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<r*x))
  rw [Nat.mul_left_comm q p,←Nat.mul_assoc p q] at hn
  have hi := h.before.delete_upper h.pair.left hr hx (by omega) (by rw [Nat.mul_assoc];omega)
  rw [←delete_quot hu hr.large hx] at hv
  exact ⟨r,x,hr,hl,rfl,hx,hh,(ht.coprime_of_not_dvd hh).dvd_of_dvd_mul_right hv,
    hi,h.exchange hr (by omega) (by omega)⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.common_failure
#print axioms A211384Rounding.Peak.escape
