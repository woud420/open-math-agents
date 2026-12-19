import A211384Track22FiveRatio

/-!
# A fivefold square inequality on every prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem LowFive.large_prime (h : LowFive n b x) (hr : IsPrime r) (hn : r≠5)
    (hd : r∣x) : 7≤r := by
  have hi := hr.large
  have ho : ¬2∣r := fun ht => h.odd (Nat.dvd_trans ht hd)
  have ht : ¬3∣r := fun ht => h.third (Nat.dvd_trans ht hd)
  omega

theorem AboveTwo.five_deleted (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x d y, LowFive n b x → Removed 5 x d → Removed 5 x y → w≤d → d<y →
      fits_five d y := by
  obtain ⟨u,hu⟩ := hg.five_ratio b
  obtain ⟨v,hv⟩ := hg.triples.isolated b
  refine ⟨20+u+v,?_⟩
  intro n x d y h hd hy hw hl
  obtain ⟨q,r,t,hq,hr,hn,_,ht,hd',hy',he⟩ := hd.common hy h.pos hl
  have hh : x=q*(r*t) := by
    rw [he,hd',Nat.mul_assoc,Nat.mul_comm t r]
  have hh' := h.large_prime hq hn ⟨_,hh⟩
  have hs : q<r := Nat.lt_of_mul_lt_mul_right (by rwa [←hd',←hy'] : q*t<r*t)
  have hi := Nat.mul_lt_mul_of_pos_right (hu n x q r t h hq hr hh' hs hh (by omega)) ht
  rw [Nat.mul_assoc,Nat.mul_assoc 2,←hd',←hy'] at hi
  by_cases hs' : 10*d≤y
  · exact fits_big (by omega) hs'
  have h₁ := (h.part hd.dvd).low
  have h₂ := (h.part hy.dvd).base_low (by omega)
  have h₃ := (h.part hy.dvd).below
  have h₅ : 5*d<y+4 := Nat.lt_of_not_ge fun j =>
    hv n y (5*d) h.prior (by omega) j (by omega) (by omega) h₂ h₁
  have h₆ : y<5*d+4 := Nat.lt_of_not_ge fun j =>
    hv n (5*d) y h.prior (by omega) j (by omega) (by omega) h₁ h₂
  exact fits_close (by omega) (by omega) (by omega)

theorem AboveTwo.five_links (hg : AboveTwo) (b : Nat) :
    ∃ D, 0<D ∧ ∀ n x, LowFive n b x → Links 5 x D := by
  obtain ⟨w,hw⟩ := hg.five_deleted b
  let c := a (5*(w+20))
  refine ⟨1+b^3+c*c,by omega,?_⟩
  intro n x h d y hd hy hl
  have hh := Nat.pos_of_dvd_of_pos hd.dvd h.pos
  by_cases he : d<w+20
  · have hv := bounded_transfer (p:=5) hh (by omega : d≤w+20)
    have hu := Nat.mul_le_mul hv hv
    have hf := Nat.le_mul_of_pos_right (1+b^3+c*c)
      (q_pos (by decide : 0<5) (by omega : 0<y))
    unfold c at *
    omega
  have h₁ := (h.part hd.dvd).base_low (by omega)
  apply Nat.le_trans _ (Nat.mul_le_mul_right (Q 5 y) (by omega : b^3≤1+b^3+c*c))
  rcases hy with hy|rfl
  · have h₂ := h.part hy.dvd
    exact h.prior.five_transfer (by omega) h₂.pos h₂.below h₁ h₂.low
      (hw n x d y h hd hy (by omega) hl)
  apply h.prior.five_transfer (by omega) h.pos h.below h₁ h.low
  obtain ⟨r,hr,hn,hm⟩ := hd
  have hs := h.large_prime hr hn ⟨_,hm⟩
  rw [hm]
  exact fits_product (by omega) hs

end A211384Rounding
#print axioms A211384Rounding.LowFive.large_prime
#print axioms A211384Rounding.AboveTwo.five_deleted
#print axioms A211384Rounding.AboveTwo.five_links
