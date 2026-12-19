import A211384Track22PrimeEdge

/-!
# Shared prime contributions at two distinct greedy sources
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def FirstSupport (p q z t : Nat) :=
  ∀ w, 1<w → w∣z → w<z → ¬t∣lossDiv p q w

theorem SideSource.clean_prime (hs : SideSource p z t x u)
    (hp : 0<p) (hd : r∣u) (hr : 0<r) (he : z=r*w) :
    Nat.Coprime t (Q r (p*w)) := by
  obtain ⟨v,hv⟩ := hd
  have hh := hs.base
  rw [he,hv,Nat.mul_assoc] at hh
  rw [Nat.mul_left_cancel hr hh]
  exact hs.clean_part hp hv

theorem shared_deletion (hp : 0<p) (hq : 0<q) (hz : 1<z) (hc : ¬IsPrime z)
    (ha : SideSource p z t x u) (hb : SideSource q z t y v)
    (ht : t∣lossDiv p q z) (hr : IsPrime r) (h₁ : r∣u) (h₂ : r∣v) :
    ∃ w, 1<w ∧ z=r*w ∧ t∣lossDiv p q w := by
  obtain ⟨w,hw⟩ := Nat.dvd_trans h₁ (show u∣z from ⟨x,ha.base⟩)
  have h₀ := hr.large
  have hh := ha.clean_prime hp h₁ (by omega) hw
  have hl := hb.clean_prime hq h₂ (by omega) hw
  subst z
  have hx := prime_complement hr hc hz
  refine ⟨w,hx,rfl,(hh.mul_right hl).dvd_of_dvd_mul_left ?_⟩
  exact Nat.dvd_trans ht (loss_delete hp hq (by omega) (by omega))

theorem disjoint_sources (hp : 0<p) (hq : 0<q) (hz : 1<z) (hc : ¬IsPrime z)
    (ha : SideSource p z t x u) (hb : SideSource q z t y v)
    (ht : t∣lossDiv p q z) (hf : FirstSupport p q z t) : Nat.Coprime u v := by
  have hl := ha.larger
  have hv := Nat.gcd_pos_of_pos_left v (by omega : 0<u)
  apply Classical.byContradiction
  intro hn
  have ne : Nat.gcd u v≠1 := hn
  obtain ⟨r,hr,hd⟩ := prime_factor (by omega : 1<Nat.gcd u v)
  obtain ⟨w,hw,he,hm⟩ := shared_deletion hp hq hz hc ha hb ht hr
    (Nat.dvd_trans hd (Nat.gcd_dvd_left ..)) (Nat.dvd_trans hd (Nat.gcd_dvd_right ..))
  exact hf w hw (by rw [he];exact Nat.dvd_mul_left ..)
    (by rw [he];exact lt_index hr.large (by omega)) hm

end A211384Rounding
#print axioms A211384Rounding.SideSource.clean_prime
#print axioms A211384Rounding.shared_deletion
#print axioms A211384Rounding.disjoint_sources
