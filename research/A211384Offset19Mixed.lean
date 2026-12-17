import A211384Offset19Small

/-!
# Two oriented cofactor windows

If n is one modulo six, its cofactors are one or five modulo six.
Use the preceding term in the first orientation and the following
term in the second. The mixed case permits a lower bound on the
sum of the two jumps using only the ratio of the two weights.
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
variable {d n k l m x y u v i j b c g h w r s T : ℕ}


variable {P W L K r p q : ℕ}

def lo (v t : ℕ) := if v%6=1 then a (v-1)+t else a (v-1)+2
def hi (v t : ℕ) := if v%6=5 then a (v+1)-t else a (v-1)+M v

theorem bounds (h : Bad n) (he : ¬Earlier n) (hs : n%6=1)
    (hd : n=k*v) (hv : 26≤v) (ht : v+1<n) (hc : ¬v.Prime) :
    lo v 5≤a v ∧ a v≤hi v 5 := by
  obtain ⟨_,_,h₀,_⟩ := oriented h he hs hd hv ht hc
  have h₁ := increasing (show v-1<v by omega)
  have h₂ := increasing (show v<v+1 by omega)
  have h₃ : a (v-1)+2≤a v := by
    by_contra! hh
    exact he ⟨v,by omega,by omega,hc,by omega,by omega,by omega⟩
  have h₄ := greedy v (by omega)
  unfold jump at h₀
  rw [Nat.add_sub_cancel] at h₀
  rcases h₀ with ⟨h₀,_,h₅,_⟩|⟨h₀,_,h₅,_⟩ <;> simp only [lo,hi,h₀] <;>
    split_ifs <;> omega

theorem oriented_transfer (h : Bad n) (hs : n%6=1) (hd : d*P=a n)
    (hw : W∣a (n-1)) (hr : d ≡ r [MOD W]) (hl : L∣P)
    (hk : L∣K) (ht : r*K ≡ w [MOD W])
    (hpu : n=p*u) (hqv : n=q*v)
    (hu : P=x*a u) (hv : P=y*a v)
    (hu₀ : 26≤u) (hu₁ : u+1<n) (hu₂ : ¬u.Prime)
    (hv₀ : 26≤v) (hv₁ : v+1<n) (hv₂ : ¬v.Prime)
    (hlo : K<w*(y*lo v 5)+L*W)
    (hhi : w*(x*hi u 5)<K) : Earlier n := by
  by_contra he
  have h₁ : w*P<K := by
    apply lt_of_le_of_lt _ hhi
    rw [hu]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bounds h he hs hpu hu₀ hu₁ hu₂).2)
  have h₂ : w*(y*lo v 5)≤w*P := by
    rw [hv]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bounds h he hs hqv hv₀ hv₁ hv₂).1)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁)
    ((Nat.modEq_iff_dvd' h₁.le).mp (spacing h hd hw hr hl hk ht).symm)
  omega

private theorem gap_sum {A D : ℕ} (ha : 5≤A) (hd : 5≤D)
    (he : (A+D*7)%12=0) (hr : D%12=1 ∨ D%12=5 ∨ D%12=7 ∨ D%12=11) :
    18≤A+D := by omega

theorem mixed (h : Bad n) (he : ¬Earlier n) (hs : n%6=1)
    (hpu : n=p*u) (hqv : n=q*v) (hu : u%6=5) (hv : v%6=1)
    (hu₀ : 26≤u) (hu₁ : u+1<n) (hu₂ : ¬u.Prime)
    (hv₀ : 26≤v) (hv₁ : v+1<n) (hv₂ : ¬v.Prime)
    (hxy : x*a u=y*a v) (hr : x ≡ 7*y [MOD 12]) (hy : Nat.gcd 12 y=1) :
    18≤jump (u+1)+jump v ∧ y*a (v-1)+18*min x y≤x*a (u+1) := by
  obtain ⟨h₀,_,h₁,_⟩ := oriented h he hs hpu hu₀ hu₁ hu₂
  obtain ⟨h₂,h₃,h₄,_⟩ := oriented h he hs hqv hv₀ hv₁ hv₂
  obtain ⟨_,h₅,h₆,_⟩ := h₁.resolve_left (by omega)
  obtain ⟨_,h₇,h₈,_⟩ := h₄.resolve_right (by omega)
  have h₉ : 7*a u ≡ a v [MOD 12] := by
    apply Nat.ModEq.cancel_left_of_coprime hy
    rw [mul_left_comm,←hxy,←mul_assoc]
    exact hr.symm.mul_right _
  have h₁₁ : a u ≡ a v*7 [MOD 12] := by
    apply Nat.ModEq.trans _ (h₉.mul_right 7)
    rw [mul_comm 7 (a u),mul_assoc]
    simpa using (show 1 ≡ 7*7 [MOD 12] by decide).mul_left (a u)
  have h₁₂ : jump v ≡ a v [MOD 12] := h₇.trans h₂
  have h₁₃ : jump (u+1)+jump v*7 ≡ 0 [MOD 12] := by
    apply Nat.ModEq.trans ((h₁₂.mul_right 7).trans h₁₁.symm |>.add_left _)
    have h₁₄ : mult p u ≡ a u [MOD 12] := h₀
    exact (h₁₄.symm.add_left _).trans (show jump (u+1)+mult p u ≡ 0 [MOD 12] from h₅)
  have h₁₄ := gap_sum h₆ h₈ h₁₃ (by omega)
  have h₁₅ : 18*min x y≤x*jump (u+1)+y*jump v := by
    rw [mul_comm]
    apply le_trans (Nat.mul_le_mul_left _ h₁₄)
    rw [mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_left ..))
      (Nat.mul_le_mul_right _ (min_le_right ..))
  refine ⟨h₁₄,?_⟩
  have h₁₆ : x*a (u+1)=x*a u+x*jump (u+1) := by
    rw [←mul_add,jump,Nat.add_sub_cancel,Nat.add_sub_of_le (increasing.monotone (by omega))]
  have h₁₇ : y*a v=y*a (v-1)+y*jump v := by
    rw [←mul_add,jump,Nat.add_sub_of_le (increasing.monotone (by omega))]
  omega

end A211384Offset19
#print axioms A211384Offset19.bounds
#print axioms A211384Offset19.oriented_transfer
#print axioms A211384Offset19.mixed
