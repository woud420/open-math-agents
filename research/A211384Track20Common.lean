import A211384Track20General

/-!
# Common terms at the shifted prime and the successor of a prime power
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {j e : ℕ}

theorem minus_plus (hr : 0<r) (ho : k%2=1)
    (hf : x∣r^(2*i)-1) (hg : x∣r^k+1) : x∣r^(i.gcd k)+1 := by
  have h₁ : x∣r^(2*k)-1 := by
    rw [mul_comm,pow_mul,show (r^k)^2-1=(r^k+1)*(r^k-1) by
      simpa using Nat.pow_two_sub_pow_two (r^k) 1]
    exact dvd_mul_of_dvd_left hg _
  have h₂ := Nat.dvd_gcd hf h₁
  rw [Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_mul_left] at h₂
  have h₃ := Nat.gcd_dvd_right i k
  obtain ⟨u,hu⟩ := h₃
  have h₄ : ¬2∣u := fun h => by
    have := h.trans (show u∣k by rw [hu];exact dvd_mul_left ..)
    omega
  obtain ⟨v,hv⟩ := (show 2∣u-1 by omega)
  have h₅ : k=(2*i.gcd k)*v+i.gcd k := by
    conv_lhs => rw [hu,show u=2*v+1 by omega]
    ring
  have h₆ := h₂.trans (Nat.pow_sub_one_dvd_pow_sub_one r (dvd_mul_right _ v))
  have h₇ := ((Nat.modEq_iff_dvd' (show 1≤r^(2*i.gcd k*v) from Nat.pow_pos hr)).mpr h₆)
  have h₈ := (h₇.mul_right (r^(i.gcd k))).add_right 1
  rw [one_mul,←pow_add,←h₅] at h₈
  exact (h₈.dvd_iff dvd_rfl).mpr hg

theorem neighbor (hn : 4≤n) (ho : 2∣n) (hu : a n=a (n-1)+1)
    (hr : r.Prime) (hs : a (n-1)=r^k) (ht : t.Prime) (hd : t∣n-1) :
    ∃ i, 0< i ∧ 2*i<k ∧ a t=r^(2*i) ∧
      (a (t-1)).gcd (a n)∣r^(i.gcd k)+1 ∧
      ((a (t-1)).gcd (a n)-1)^2≤a t ∧
      ∀ x, x∣t-1 → x∣n → (a x-1)^2≤a t := by
  obtain ⟨_,hk,_,_,h⟩ := even_shape hn ho hu hr hs
  obtain ⟨i,hi,hl,he⟩ := h _ ht hd
  have ht' : 3≤t := by
    have := ht.two_le
    have : ¬2∣t := fun h' => by have := h'.trans hd;omega
    omega
  have h₀ := OMA.A211384.prime_increment t ht' ht
  have h₁ := minus_plus (i:=i) hr.pos hk
    (by rw [←he,h₀,Nat.add_sub_cancel];exact Nat.gcd_dvd_left .. :
      (a (t-1)).gcd (a n)∣r^(2*i)-1)
    (by rw [←hs,←hu];exact Nat.gcd_dvd_right ..)
  have h₂ : (a (t-1)).gcd (a n)≤r^i+1 :=
    (Nat.le_of_dvd (Nat.succ_pos _) h₁).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right hr.pos (Nat.gcd_le_left k hi)) 1)
  have aux (v : ℕ) (hv : v≤(a (t-1)).gcd (a n)) : (v-1)^2≤a t := by
    rw [he,mul_comm 2,pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  refine ⟨i,hi,hl,he,h₁,aux _ le_rfl,fun x hx hx' => aux _ ?_⟩
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (pos _ (by omega : 0<n)))
    (Nat.dvd_gcd (term_dvd hx) (term_dvd hx'))

end A211384Track20
#print axioms A211384Track20.minus_plus
#print axioms A211384Track20.neighbor
