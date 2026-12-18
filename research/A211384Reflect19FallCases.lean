import A211384Reflect19Fall

/-!
# Prime cofactor dichotomy and a residue obstruction

At a prime k the two quotients B,D from the earlier drop are
1+E a(k−1), 1+E a(k). In particular a quotient U smaller than
a(k)² forces exact multiplication on both sides of n.
In two residue classes a composite k is automatic.
-/

namespace A211384Reflect19

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global
set_option maxHeartbeats 2500000

variable {n p q l V c i j r s R k : ℕ}


namespace Aligned
variable {B D t G : ℕ}

theorem Fall.prime (f : Fall k t G V B D) (hk : k.Prime) (hk' : 3≤k) :
    B=(D-B)*a (k-1)+1 ∧ D=(D-B)*a k+1 ∧
    (V+1=a k ∨ a k^2≤V+1) := by
  obtain ⟨h₀,_,h₁,h₂⟩ := f.exact (by omega)
  have he := OMA.A211384.prime_increment k hk' hk
  rw [show a k-a (k-1)=1 by omega,mul_one] at h₁ h₂
  refine ⟨h₁,h₂,?_⟩
  rcases h₀.eq_or_lt with h|h
  · left
    rw [h,Nat.sub_self,zero_mul,zero_add] at h₁
    rw [f.left,h,h₁,mul_one]
  right
  have := Nat.le_mul_of_pos_left (a (k-1)) (show 0<D-B by omega)
  rw [f.left,sq]
  exact Nat.mul_le_mul_left _ (by omega)

theorem prime_case (h : Aligned n p q l V) (hk : (l+1).Prime) (hl : 2≤l)
    (hu : V+1<a (l+1)^2) :
    V=a l ∧ mult (q-p) l=a q-a p ∧ mult (q-p) (l+1)=a q-a p ∧
    (∀ i, p≤ i → i≤q → mult l i=a l) := by
  obtain ⟨B,D,hf⟩ := h.fall
  have hv := (hf.prime hk (by omega)).2.2.resolve_right hu.not_ge
  have hs := OMA.A211384.prime_increment (l+1) (by omega) hk
  rw [Nat.add_sub_cancel] at hs
  have he : V=a l := by omega
  have h₀ : B=1 := Nat.mul_left_cancel (pos _ (by omega : 0<l+1))
    (by rw [←hf.left,mul_one,hv])
  have h₁ : D=1 := Nat.mul_left_cancel (pos _ h.size)
    (by have := hf.right;rw [Nat.add_sub_cancel] at this;rw [←this,mul_one,he])
  have hr := hf.prior
  rw [Nat.add_sub_cancel,h₁,mul_one] at hr
  refine ⟨he,hr,by rw [hf.head,h₀,mul_one],fun i hi hi' => ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (pos _ (h.left.pos.trans_le hi))
  rw [←mult_eq,←he,mul_comm V]
  exact A211384Adjacent.saturated h.bad h.second h.top h.prior
    (by rw [h.first];exact dvd_mul_left ..) h.left.pos hi hi' he

theorem mod_three (h : Aligned n p q l V) (hp : 3<p) :
    ((q-p)%3=1 → 3∣l) ∧ ((q-p)%3=2 → 3∣l+1) := by
  obtain ⟨h₀,h₁,_⟩ := h.cofactor
  have hp' : ¬3∣p := fun hh => Nat.not_prime_of_dvd_of_ne hh (by decide) hp.ne h.left
  have hq' : ¬3∣q := fun hh => Nat.not_prime_of_dvd_of_ne hh (by decide) (hp.trans h.order).ne h.right
  have h₂ := congrArg (·%3) h₀
  have h₃ := congrArg (·%3) h₁
  rw [Nat.mul_mod] at h₂ h₃
  constructor
  · intro ht
    rw [ht,mul_one,Nat.mod_mod] at h₂ h₃
    omega
  intro ht
  rw [ht] at h₂ h₃
  by_contra hb
  rcases (show l%3=0 ∨ (l+1)%3=2 by omega) with hh|hh
  · rw [show (l+1)%3=1 by omega] at h₃;omega
  rw [show l%3=1 by omega] at h₂;omega

theorem residue_descent (h : Aligned n p q l V) (hl : 25≤l)
    (hr : 2∣l+1 ∨ (q-p)%3=2)
    (hs : mult (q-p) l < mult (q-p) (l+1) + (a q-a p)) :
    Bad (l+1) ∧ Earlier n := by
  apply h.drop_descent hl _ hs
  rcases hr with hd|hd
  · exact Nat.not_prime_of_dvd_of_ne hd (by decide) (by omega)
  have := h.cofactor.2.2
  exact Nat.not_prime_of_dvd_of_ne ((h.mod_three (by omega)).2 hd) (by decide) (by omega)

end Aligned
end A211384Reflect19
#print axioms A211384Reflect19.Aligned.Fall.prime
#print axioms A211384Reflect19.Aligned.prime_case
#print axioms A211384Reflect19.Aligned.mod_three
#print axioms A211384Reflect19.Aligned.residue_descent
