import A211384Track22PrimeGrid

/-!
# A grid of denominator divisors at a first occurrence
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem FirstSupport.flip (hf : FirstSupport p q z t) (hp : 0<p) (hq : 0<q) :
    FirstSupport q p z t :=
  fun _ hw hd hl hh => hf _ hw hd hl (loss_flip hq hp (by omega) hh)

theorem Peak.origin_pair (h : Peak p q z) (hz : 3≤z)
    (hs : share p q z (a (z-1)+2)) (hf : (test p q z).fits (proposal a z 1 z))
    (ht : IsPrime t) (hd : t∣lossDiv p q z) :
    ¬IsPrime z ∧ ∃ x u y v, SideSource p z t x u ∧ SideSource q z t y v := by
  obtain ⟨hh,_,hp,hq⟩ := (h.crossing hz).triple_reset hs hf
  have hg := Nat.dvd_trans hd (loss_common (by have := h.pair.left.large;omega : 0<p)
    (by omega : 0<z))
  obtain ⟨x,u,hu⟩ := side_source h.pair.left (by omega) hp ht (Nat.dvd_trans hg (Nat.gcd_dvd_left ..))
  obtain ⟨y,v,hv⟩ := side_source h.pair.right (by omega) hq ht (Nat.dvd_trans hg (Nat.gcd_dvd_right ..))
  refine ⟨fun he => ?_,x,u,y,v,hu,hv⟩
  have := positive (by omega : 0<z-1)
  have := prime_step he hz
  omega

theorem Peak.fresh (h : Peak p q z) (hz : 3≤z)
    (hs : share p q z (a (z-1)+2)) (hf : (test p q z).fits (proposal a z 1 z))
    (ht : IsPrime t) (hd : t∣lossDiv p q z) (ha : PriorAvoids t (p*q*z)) :
    p≠q ∧ ∃ x u y v, SideSource p z t x u ∧ SideSource q z t y v ∧
      Nat.Coprime u v ∧ Nat.lcm x y=z ∧ 1<x ∧ 1<y ∧
      ∀ k, t^k∣lossDiv p q z →
      (∀ r w, 1<r → r∣u → z=r*w → t^k∣lossDiv p r (q*w)) ∧
      (∀ s w, 1<s → s∣v → z=s*w → t^k∣lossDiv q s (p*w)) ∧
      (∀ r s w, IsPrime r → IsPrime s → r∣u → s∣v → z=r*(s*w) → t^k∣lossDiv r s (p*(q*w))) := by
  obtain ⟨hc,x,u,y,v,hl,hg⟩ := h.origin_pair hz hs hf ht hd
  have hu := hl.larger
  have hv := hg.larger
  have hp : 0<p := by have := h.pair.left.large;omega
  have hq : 0<q := by have := h.pair.right.large;omega
  have hi := ha.first h.pair
  have hn : p≠q := by
    intro he
    subst q
    have hh := disjoint_sources hp hp h.base hc hl hl hd hi
    have hh' := hh.gcd_eq_one
    rw [Nat.gcd_self] at hh'
    omega
  have hh := disjoint_sources hp hq h.base hc hl hg hd hi
  obtain ⟨d,hd',h₁,h₂,_,he⟩ := source_overlap hl hg hh
  have hx : 1<x := Nat.lt_of_lt_of_le hv (by rw [h₁];exact Nat.le_mul_of_pos_right _ hd')
  have hy : 1<y := Nat.lt_of_lt_of_le hu (by rw [h₂];exact Nat.le_mul_of_pos_right _ hd')
  refine ⟨hn,x,u,y,v,hl,hg,hh,he,hx,hy,?_⟩
  intro k hk
  exact ⟨hl.transfer_all hi hp hq ht hk hx,
    hg.transfer_all (hi.flip hp hq) hq hp ht (loss_flip hp hq (by omega) hk) hy,
    fun _ _ _ => sources_grid ha h.pair hl hg (by omega) ht hk⟩

end A211384Rounding
#print axioms A211384Rounding.FirstSupport.flip
#print axioms A211384Rounding.Peak.origin_pair
#print axioms A211384Rounding.Peak.fresh
