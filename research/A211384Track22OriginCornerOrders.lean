import A211384Track22OriginCornerSplit

/-!
# Transferring repeated prime powers with no global denominator size bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_shared_deletion (hp : 0<p) (hq : 0<q) (hz : 1<z) (hc : ¬IsPrime z)
    (ha : SideSource p z t x u) (hb : SideSource q z t y v)
    (ht : t^k∣lossDiv p q z) (hr : IsPrime r) (h₁ : r∣u) (h₂ : r∣v) :
    ∃ w, 1<w ∧ z=r*w ∧ t^k∣lossDiv p q w := by
  obtain ⟨w,hw⟩ := Nat.dvd_trans h₁ (show u∣z from ⟨x,ha.base⟩)
  have h₀ := hr.large
  have hh := ha.clean_prime hp h₁ (by omega) hw
  have hl := hb.clean_prime hq h₂ (by omega) hw
  subst z
  have hx := prime_complement hr hc hz
  refine ⟨w,hx,rfl,((hh.mul_right hl).pow_left k).dvd_of_dvd_mul_left ?_⟩
  exact Nat.dvd_trans ht (loss_delete hp hq (by omega) (by omega))

theorem corner_disjoint (hp : 0<p) (hq : 0<q) (hz : 1<z) (hc : ¬IsPrime z)
    (ha : SideSource p z t x u) (hb : SideSource q z t y v)
    (ht : t^k∣lossDiv p q z) (hf : FirstSupport p q z (t^k)) : Nat.Coprime u v := by
  have hl := ha.larger
  have hv := Nat.gcd_pos_of_pos_left v (by omega : 0<u)
  apply Classical.byContradiction
  intro hn
  have ne : Nat.gcd u v≠1 := hn
  obtain ⟨r,hr,hd⟩ := prime_factor (by omega : 1<Nat.gcd u v)
  obtain ⟨w,hw,he,hm⟩ := corner_shared_deletion hp hq hz hc ha hb ht hr
    (Nat.dvd_trans hd (Nat.gcd_dvd_left ..)) (Nat.dvd_trans hd (Nat.gcd_dvd_right ..))
  exact hf w hw (by rw [he];exact Nat.dvd_mul_left ..)
    (by rw [he];exact lt_index hr.large (by omega)) hm

theorem corner_orders (hp : 0<p) (hq : 0<q)
    (ha : SideSource p z t x u) (hb : SideSource q z t y v)
    (ht : IsPrime t) (hd : t^(b+(c+k))∣lossDiv p q z)
    (hr : 1<r) (hs : 1<s) (h₁ : r∣u) (h₂ : s∣v) (he : z=r*(s*w))
    (hu : ¬t^(b+1)∣lossDiv p q (s*w)) (hv : ¬t^(c+1)∣lossDiv r p (q*w))
    (hu' : ¬t^(b+1)∣lossDiv p q (r*w)) :
    t^(c+k)∣lossDiv p r (q*(s*w)) ∧ t^(c+k)∣lossDiv q s (p*(r*w)) ∧
    t^k∣lossDiv r s (p*(q*w)) := by
  have hx := ha.clean_prime hp h₁ (by omega) he
  have hy := hb.clean_prime hq h₂ (by omega) (he.trans (Nat.mul_left_comm r s w))
  have hz : 0<z := by rw [ha.base];exact Nat.mul_pos (Nat.zero_lt_of_lt ha.larger) ha.positive
  have hw := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (by omega : 0<r*(s*w)))
  have hh := loss_flip hp hq hz hd
  rw [he] at hd
  rw [he,Nat.mul_left_comm r s] at hh
  obtain ⟨hl,hg⟩ := corner_split_both hp hq (by omega) (by omega) hw ht hx hy hd hu hv
  exact ⟨hl,corner_split_one hq hp (by omega) (Nat.mul_pos (by omega : 0<r) hw) ht hy hh
    (fun h=>hu' (loss_flip hq hp (Nat.mul_pos (by omega) hw) h)),hg⟩

end A211384Rounding
#print axioms A211384Rounding.corner_shared_deletion
#print axioms A211384Rounding.corner_disjoint
#print axioms A211384Rounding.corner_orders
