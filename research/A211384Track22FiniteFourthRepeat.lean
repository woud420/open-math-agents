import A211384Track22FiniteFourthPayment
import A211384Track22FiniteRungMany

/-!
# Saving one square-root factor at all but two lower endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem root_product (hz : 1<z) (hs : SmallFour z) (hw : 0<w)
    (he : ∀ b, RungCover z w b → u∣b) :
    u*a (Nat.sqrt z)^(z.primeFactors.card-2)≤∏ s∈z.primeFactors,a (w*(z/s)) := by
  obtain ⟨r,x,rfl,ht⟩ := tie_least_exists hz
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hp : 0<∏ s∈(r*x).primeFactors,rootCost r w x s := by
    apply Finset.prod_pos
    intro s hs'
    have hh := positive (Nat.mul_pos hw (tie_mass_div hs').1)
    rw [←rootCost_eq ht.1 hx hs'] at hh
    exact Nat.pos_of_mul_pos_right hh
  apply le_trans (Nat.mul_le_mul (Nat.le_of_dvd hp (he _ (rootCost_cover ht.1 hx w)))
    (ht.payment hx hs hw))
  rw [←Finset.prod_mul_distrib]
  exact le_of_eq (Finset.prod_congr rfl fun _ hs'=>rootCost_eq ht.1 hx hs')

theorem Prior.root_repeat (h : Prior n) (hp : IsPrime p) (hz : 1<z) (hn : z≤n)
    (hs : SmallFour z) (hw : 0<w) (ht : ∀ r∈z.primeFactors,p^k*w<r) (ho : 2<p)
    (he : ∀ b, RungCover z w b → a (w*z)∣b)
    (hf : ∀ b, RungCover z (p*w) b → u*a (w*z)∣b) :
    u^k*a (w*z)*a (Nat.sqrt z)^(z.primeFactors.card-2)≤a (z-1)^z.primeFactors.card := by
  have hd := rung_lower_quot (by omega : 0<z) (by omega) hw hf (u:=u) rfl
  rw [Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hd _) (root_product hz hs hw he))
    (h.rung_product_upper hp (by omega) hn hs hw ht ho)

theorem Peak.root_side (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : ∀ r∈z.primeFactors,p^k<r) (hp : 3≤p) :
    Q p z^k*a z*a (Nat.sqrt z)^(z.primeFactors.card-2)≤a (z-1)^z.primeFactors.card := by
  have hv := h.high_slot (by omega) hs hf hh
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hq := h.pair.right.large
  have hu : ∀ b, RungCover z 1 b → a (1*z)∣b := by
    intro b he
    rw [Nat.one_mul,ha]
    by_contra! hm
    obtain ⟨s,i,hs,hi,hv⟩ := missing_modulus hm
    exact hv (by simpa only [Nat.one_mul] using he s i hs hi)
  have hw : ∀ b, RungCover z (p*1) b → Q p z*a (1*z)∣b := by
    intro b he
    rw [Nat.mul_one] at he
    rw [Nat.one_mul,quot]
    exact he.one h.pair.left ha hb
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have hr := h.before.root_repeat h.pair.left h.base hn hv.2.1
    (by decide : 0<1) (k:=k) (by simpa only [Nat.mul_one] using ht) hp hu hw
  rwa [Nat.one_mul] at hr

end A211384Rounding
#print axioms A211384Rounding.root_product
#print axioms A211384Rounding.Prior.root_repeat
#print axioms A211384Rounding.Peak.root_side
