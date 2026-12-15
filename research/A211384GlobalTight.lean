import A211384GlobalBounds

/-!
# Strict comparison on short scales for distinct odd primes

If p<q<2p, the short grid lies in [p,q]. In the reverse orientation
equality at the grid bound would imply a(q)=a(p)+1, impossible as
both primes are odd. For q≥2p the scale at 2s suffices in either
orientation.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Adjacent
set_option maxHeartbeats 5000000

def Tight (k l U V : ℕ) :=
  ∀ s C, 0<s → s≤14 → 2*s<k-l → Scale s C → 1<C → V+C<U

private theorem far {p q k l U V s C : ℕ} (hp : 2≤p) (h : 2*p≤q)
    (ha : a (k*p)=a p*U) (hv : a q*V≤a p*U+1)
    (hs : 0<s) (hd : 2*s<k-l) (hC : Scale s C) : V+C<U := by
  have hp₀ : p≤a p := increasing.id_le p
  have h₀ : 2*a p≤a q := by
    have h₁ := Nat.mul_le_mul_right (a p) (mult_lower (by omega : 0<p) 2)
    rw [←mult_eq] at h₁
    exact h₁.trans (increasing.monotone h)
  have h₁ : 2*V≤U := by
    by_contra! h'
    have h₂ := Nat.mul_le_mul_left (a p) h'
    rw [Nat.mul_succ,←mul_assoc,mul_comm (a p) 2] at h₂
    have := Nat.mul_le_mul_right V h₀
    omega
  have h₂ : 2*C<U := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a p)
    rw [mul_comm U,←ha,mul_assoc]
    have h₃ := Nat.mul_le_mul_right (a (s*p)) (mult_lower (by positivity : 0<s*p) 2)
    rw [←mult_eq] at h₃
    apply ((Nat.mul_le_mul_left 2 (hC p (by omega))).trans h₃).trans_lt
    rw [←mul_assoc]
    exact increasing (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  omega

theorem forward_tight {p q k l n U V : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hn : n=k*p) (hn' : n-1=l*q) (hd : k-l≤30) :
    Tight k l U V := by
  intro s C hs hs' h hC _
  have := hu.1
  have := hu.2.2.2.2
  by_cases h₀ : q<2*p
  · obtain ⟨m,u,hm,hj,h₁⟩ := short_grid hp hpq hu (by omega : n-1≤k*p)
      (by omega : k*p≤l*q+1) h₀ hs (by omega) h (by omega)
    have h₂ : s*((m+1-1)*((m+1)*u))<n := by
      rw [Nat.add_sub_cancel,←mul_assoc]
      exact (Nat.mul_le_mul h₁ hj).trans_lt (by omega)
    simpa only [mul_one] using grid (by omega) hpq hu ha hb hC hm hj h₂
  exact far hp (by omega : 2*p≤q) (by rwa [←hn]) (by omega) hs h hC

theorem reverse_tight {p q k l n U V : ℕ} (hp : 2≤p) (hpq : p+1<q)
    (hu : Bad n) (ha : a (n-1)=a p*U) (hb : a n=a q*V)
    (hn : n-1=k*p) (hn' : n=l*q) (hd : k-l≤30) :
    Tight k l U V := by
  intro s C hs hs' h hC hc
  have := hu.1
  have := hu.2.2.2.2
  by_cases h₀ : q<2*p
  · obtain ⟨m,u,hm,hj,h₁⟩ := short_grid hp (by omega : p<q) hu (by omega : n-1≤k*p)
      (by omega : k*p≤l*q+1) h₀ hs (by omega) h (by omega)
    have h₂ : s*(m*((m+1)*u))≤n := by
      rw [←mul_assoc]
      exact (Nat.mul_le_mul h₁ hj).trans (by omega)
    obtain ⟨h₃,h₄⟩ := rev_grid hp (by omega) hu ha hb hC hm hj h₂
    by_contra! hh
    have := h₄ (by omega) hc
    have := increasing hpq
    have := increasing (show p<p+1 by omega)
    omega
  exact far hp (by omega : 2*p≤q) (by rwa [←hn]) (by omega) hs h hC

private theorem step {s C : ℕ} (h : Scale s C) : Scale (s+1) (C+1) := by
  intro x hx
  have h₀ := (h _ hx).trans_lt
    (increasing (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self s) hx))
  rw [mult_eq] at h₀ ⊢
  exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h₀)

private theorem combine {r s B C : ℕ} (hr : Scale r B) (hs : Scale s C)
    (h : 0<s) : Scale (r*s) (B*C) := by
  intro x hx
  rw [mul_assoc,mul_assoc]
  exact (Nat.mul_le_mul_left _ (hs _ hx)).trans (hr _ (Nat.mul_pos h hx))

def lower (d : ℕ) : ℕ :=
  [1,1,2,4,6,7,8,9,12,16,21,22,24,25,26][d/2]?.getD 0

theorem Tight.bound {k l U V : ℕ} (ht : Tight k l U V) (hd : k-l≤29)
    (he : (k-l)%2=1) (h : V+2≤U) : lower (k-l)<U-V := by
  have h₂ : Scale 2 2 := by
    intro x hx
    rw [mult_eq]
    exact Nat.mul_le_mul_right _ (mult_lower hx 2)
  have h₃ : Scale 3 4 := fun _ hx => triple hx
  have h₁₂ : Scale 12 24 := combine h₃ four (by decide)
  have H : ∀ s : Fin 15, 2≤ s.val → Scale s.val (lower (2*s.val)) := by
    intro s hs
    fin_cases s
    · contradiction
    · contradiction
    · exact h₂
    · exact h₃
    · exact four
    · exact five
    · exact step five
    · exact step (step five)
    · exact combine h₂ four (by decide)
    · exact combine h₃ h₃ (by decide)
    · exact ten
    · exact step ten
    · exact h₁₂
    · exact step h₁₂
    · exact step (step h₁₂)
  have H' : ∀ d : Fin 30, d.val%2=1 → 4≤d.val →
      lower (2*(d.val/2))=lower d.val ∧ 1< lower d.val := by decide +kernel
  by_cases h' : 4≤k-l
  · have hpos : 0<(k-l)/2 := by omega
    obtain ⟨heq,hc⟩ := H' ⟨k-l,by omega⟩ he h'
    have hs := H ⟨(k-l)/2,by omega⟩ (by dsimp;omega)
    change Scale ((k-l)/2) (lower (2*((k-l)/2))) at hs
    change lower (2*((k-l)/2))=lower (k-l) at heq
    rw [heq] at hs
    have := ht _ _ hpos (by omega) (by omega) hs hc
    omega
  have h₀ : (k-l)/2=0 ∨ (k-l)/2=1 := by omega
  unfold lower
  rcases h₀ with h₀|h₀ <;> rw [h₀] <;> change 1<U-V <;> omega

#print axioms forward_tight
#print axioms reverse_tight
#print axioms Tight.bound
end A211384Global
