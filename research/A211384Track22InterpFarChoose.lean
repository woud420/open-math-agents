import A211384Track22InterpFarTwo

/-!
# Choosing a quotient to cover both jump costs
-/
namespace A211384Rounding

variable {r s q i j x n : Nat}

theorem interp_far_two_make (hq : 3≤q) (ho : ¬2∣q) (hr : 3≤r) (hi : r*i<2*s)
    (hu : 2*s<r*i+r)
    (he : (r=5 ∧ (s=11 ∨ s=17)) ∨ (r=7 ∧ s=17) ∨ (13≤r ∧ 2*s<5*r ∧ 2*r<s)) :
    ∃ j, 0<j ∧ ¬2∣j ∧ s*q≤(2*r-1)*j ∧ 2*j≤i*q := by
  by_cases h₀ : s=17 ∧ r=5
  · obtain ⟨rfl,rfl⟩ := h₀
    rw [show i=6 by omega]
    exact ⟨3*q,by omega,by omega,by omega,by omega⟩
  have ht : i=4 ∧ 3*s≤5*(2*r-1) := by
    rcases he with ⟨rfl,h⟩|⟨rfl,rfl⟩|⟨h,h',h''⟩
    · omega
    · omega
    have hi' : i<5 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=r)
      rw [Nat.mul_comm r 5]
      omega
    have : 4≤i := by
      apply Nat.le_of_not_lt
      intro hn
      have := Nat.mul_le_mul_left r (show i≤3 by omega)
      rw [Nat.mul_comm r 3] at this
      omega
    omega
  rw [ht.1]
  refine ⟨2*q-1,by omega,by omega,?_,by omega⟩
  have h₁ := Nat.mul_le_mul_right q ht.2
  have h₂ := Nat.mul_le_mul_left (2*r-1) (show 5*q≤3*(2*q-1) by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₁
  rw [Nat.mul_left_comm _ 5,Nat.mul_left_comm _ 3] at h₂
  omega

theorem Prior.interp_far_choose (h : Prior n) (hx : 1<x)
    (hr : IsPrime r) (hs : IsPrime s) (hq : IsPrime q) (hg : 3≤r) (hg' : 3≤q)
    (hl : 2*r<s ∨ r=3 ∧ s=5) (hn : r*(s*x)<n) (he : Q r (s*x)=Q r x)
    (hc : ¬(r=3 ∧ (s=7 ∨ (s=13 ∧ q=7)))) :
    ∃ i j k, 0<i ∧ r*i<2*s ∧ 0<j ∧ 0<k ∧ (¬2∣k ∨ ¬2∣j) ∧
      s*q≤(2*r-1)*j ∧ k*j≤i*q ∧ a (r*(s*x))^2 ≤ a (r*(s*x)-1)^2*Q k x := by
  have ho := odd_prime_not_even hr hg
  have ho' := odd_prime_not_even hs (by omega)
  have ho'' := odd_prime_not_even hq hg'
  have hn' : q≠9 := fun h'=>by subst q;have := hq.factors 3 ⟨3,rfl⟩;omega
  by_cases hf : r=3 ∧ (s=5 ∨ s=13)
  · obtain ⟨rfl,hf⟩ := hf
    have hh := h.interp_far_pair hx hn he (interp_far_fit hg ho ho' hl (by omega))
    rcases hf with rfl|rfl
    · exact ⟨3,q,3,by decide,by decide,by omega,by decide,.inl (by decide),
        by omega,by omega,hh⟩
    have h₁ : q≠7 := fun h' => hc ⟨rfl,.inr ⟨rfl,h'⟩⟩
    rcases show q=3 ∨ q=5 ∨ 11≤q by omega with h₁|h₁|h₁ <;>
     exact ⟨8,8*q/3,3,by decide,by decide,by omega,by decide,.inl (by decide),
        by omega,by omega,hh⟩
  have hl' : 2*r<s := by omega
  let i := 2*s/r
  have hi : 4≤i := (Nat.le_div_iff_mul_le (by omega : 0<r)).mpr (by omega)
  have hu : r*i<2*s := by
    apply Nat.lt_of_le_of_ne (Nat.mul_div_le _ _)
    intro ht
    have hu := (hr.coprime_of_not_dvd (by
        intro hd
        have := Nat.le_of_dvd (by decide : 0<2) hd
        omega)).dvd_of_dvd_mul_left (show r∣2*s from ⟨i,ht.symm⟩)
    have := hs.factors r hu
    omega
  have hv : 2*s<r*i+r := by
    have := Nat.div_add_mod (2*s) r
    have := Nat.mod_lt (2*s) (by omega : 0<r)
    unfold i
    omega
  by_cases ht : (r=5 ∧ (s=11 ∨ s=17)) ∨ (r=7 ∧ s=17) ∨ (13≤r ∧ 2*s<5*r)
  · have hh := h.interp_far_two hx ho hn he (interp_far_two_fit hg ho hl' ht)
    obtain ⟨j,hj,hj',h₁,h₂⟩ := interp_far_two_make hg' ho'' hg hu hv (by omega)
    exact ⟨i,j,2,by omega,hu,hj,by decide,.inr hj',h₁,h₂,hh⟩
  have hh := h.interp_far_pair hx hn he (interp_far_fit hg ho ho' hl (by omega))
  have hd := interp_far_room hr hs hg hl' hi hu hv (by omega)
  have h₀ : q=5 → i=4 → 13≤r → False := by
    intro _ hi' hr'
    rw [hi',Nat.mul_comm r 4] at hv
    omega
  obtain ⟨j,hj,h₁,h₂⟩ := interp_far_make hg hi hg' ho'' hn' hd h₀
  exact ⟨i,j,3,by omega,hu,hj,by decide,.inl (by decide),h₁,h₂,hh⟩

end A211384Rounding
#print axioms A211384Rounding.interp_far_two_make
#print axioms A211384Rounding.Prior.interp_far_choose
