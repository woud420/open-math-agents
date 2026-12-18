import A211384Reflect19Stair

/-!
# Charging prime divisors of the row term

At each prime t in (p,q] choose one of the two offsets divisible
by the prime power S. The chosen offsets strictly increase after
skipping one prime. If S is coprime to every a(t), all the right
offsets are divisible by S and there is no loss.
-/

namespace A211384Reflect19

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global
set_option maxHeartbeats 2500000

variable {n p q l V c i j r s R k : ℕ}


namespace Aligned
variable {e S : ℕ}

private theorem spaced (x : Fin k → ℕ) (hx : ∀ i, 0<x i ∧ S∣x i ∧ x i≤R)
    (hs : ∀ i j : Fin k, i.val+2≤j.val → x i<x j) : (k+1)/2*S ≤ R := by
  have hi (i : Fin k) : ((i.val+2)/2)*S ≤ x i := by
    obtain ⟨i,hi⟩ := i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      obtain ⟨hx₀,hd,_⟩ := hx ⟨i,hi⟩
      by_cases h : i<2
      · rw [show ((⟨i,hi⟩ : Fin k).val+2)/2=1 by change (i+2)/2=1;omega,one_mul]
        exact Nat.le_of_dvd hx₀ hd
      let u : Fin k := ⟨i-2,by omega⟩
      let v : Fin k := ⟨i,hi⟩
      have h₀ := Nat.le_of_dvd (Nat.sub_pos_of_lt (hs u v (by simp [u,v];omega)))
        (Nat.dvd_sub hd (hx u).2.1)
      have h₁ : ((u.val+2)/2)*S≤x u := ih (i-2) (by omega) u.isLt
      change ((v.val+2)/2)*S≤x v
      rw [show (v.val+2)/2=(u.val+2)/2+1 by simp [u,v];omega,add_mul,one_mul]
      have := hs u v (by simp [u,v];omega)
      omega
  by_cases hk : 0<k
  · let i : Fin k := ⟨k-1,by omega⟩
    have h₀ := (hi i).trans (hx i).2.2
    rwa [show i.val+2=k+1 by simp [i];omega] at h₀
  rw [show k=0 by omega];simp

private theorem charge (h : Aligned n p q l V) (hc : c≤l)
    (h₀ : e*a c < mult c p) (h₁ : mult c q < (e+1)*a c)
    (f : Fin k ↪o ℕ) (hf : ∀ i, p<f i ∧ f i≤q ∧ (f i).Prime)
    (ht : ∀ i, S∣mult c (f i-1)-e*a c ∨ S∣mult c (f i)-e*a c) :
    (k+1)/2*S ≤ mult c q-e*a c := by
  let x (i : Fin k) := mult c (f i-1)-e*a c
  let y (i : Fin k) := mult c (f i)-e*a c
  have pair (i : Fin k) : 0<x i ∧ x i<y i := by
    obtain ⟨hp,hq,ht'⟩ := hf i
    have h₂ := h.pair_step hc h₀ h₁ hp hq ht'
    exact ⟨h₂.1,h₂.2.1⟩
  have h₂ (i : Fin k) : ∃ z, x i≤z ∧ z≤y i ∧ S∣z := by
    rcases ht i with h'|h'
    · exact ⟨x i,le_rfl,(pair i).2.le,h'⟩
    exact ⟨y i,(pair i).2.le,le_rfl,h'⟩
  choose z hz hz' hz'' using h₂
  have chain (i j : Fin k) (hij : i<j) : y i≤x j := by
    have h₃ := f.strictMono hij
    have h₄ := (hf i).1
    have h₅ := (hf j).2.1
    exact Nat.sub_le_sub_right (h.monotone hc (by omega) (show f i≤f j-1 by omega)
      (by omega)) _
  apply spaced z
  · intro i
    refine ⟨(pair i).1.trans_le (hz i),hz'' i,(hz' i).trans ?_⟩
    exact Nat.sub_le_sub_right (h.monotone hc (by have := (hf i).1;omega) (hf i).2.1 le_rfl) _
  intro i j hij
  let u : Fin k := ⟨i.val+1,by omega⟩
  have hi : i<u := by simp [u,Fin.lt_def]
  have hj : u<j := by change i.val+1<j.val;omega
  exact ((hz' i).trans (chain i u hi)).trans_lt ((pair u).2.trans_le
    ((chain u j hj).trans (hz j)))

theorem prime_cost (h : Aligned n p q l V) (hc : c≤l)
    (h₀ : e*a c < mult c p) (h₁ : mult c q < (e+1)*a c)
    (f : Fin k ↪o ℕ) (hf : ∀ i, p<f i ∧ f i≤q ∧ (f i).Prime)
    (hs : s.Prime) (hd : s^j∣a c) :
    (k+1)/2*s^j ≤ mult c q-e*a c :=
  h.charge hc h₀ h₁ f hf (fun i =>
    (h.pair_step hc h₀ h₁ (hf i).1 (hf i).2.1 (hf i).2.2).2.2.2 _ _ hs hd)


theorem coprime_cost (h : Aligned n p q l V) (hc : c≤l)
    (h₀ : e*a c < mult c p) (h₁ : mult c q < (e+1)*a c)
    (f : Fin k ↪o ℕ) (hf : ∀ i, p<f i ∧ f i≤q ∧ (f i).Prime)
    (hd : S∣a c) (hs : ∀ i, S.Coprime (a (f i))) :
    k*S ≤ mult c q-e*a c := by
  let y (i : Fin k) := mult c (f i)-e*a c
  have pair (i : Fin k) : 0<y i ∧ S∣y i := by
    obtain ⟨hp,hq,ht⟩ := hf i
    have h₂ := h.pair_step hc h₀ h₁ hp hq ht
    have h₃ : S∣mult c (f i) := (hs i).dvd_of_dvd_mul_right
      (hd.trans (by rw [←mult_eq];exact term_dvd (dvd_mul_right ..)))
    exact ⟨h₂.1.trans h₂.2.1,Nat.dvd_sub h₃ (dvd_mul_of_dvd_right hd _)⟩
  have chain (i j : Fin k) (hij : i<j) : y i<y j := by
    have h₂ := f.strictMono hij
    have h₃ := (hf i).1
    have h₄ := (hf j).2.1
    exact (Nat.sub_le_sub_right (h.monotone hc (by omega) (show f i≤f j-1 by omega)
      (by omega)) _).trans_lt (h.pair_step hc h₀ h₁ (hf j).1 h₄ (hf j).2.2).2.1
  have bound (i : Fin k) : (i.val+1)*S≤y i := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero =>
      obtain ⟨hx,hd'⟩ := pair ⟨0,hi⟩
      simpa using Nat.le_of_dvd hx hd'
    | succ i ih =>
      let u : Fin k := ⟨i,by omega⟩
      let v : Fin k := ⟨i+1,hi⟩
      have h₂ := chain u v (by simp [u,v])
      have h₄ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂)
        (Nat.dvd_sub (pair v).2 (pair u).2)
      have h₅ : (i+1)*S≤y u := ih u.isLt
      change (i+1+1)*S≤y v
      rw [add_mul,one_mul];omega
  by_cases hk : 0<k
  · let i : Fin k := ⟨k-1,by omega⟩
    have h₂ := bound i
    rw [show i.val+1=k by unfold i;simp;omega] at h₂
    exact h₂.trans (Nat.sub_le_sub_right
      (h.monotone hc (by have := (hf i).1;omega) (hf i).2.1 le_rfl) _)
  rw [show k=0 by omega,zero_mul];omega

theorem descent_at_q (h : Aligned n p q l V)
    (hr : r.Prime) (hr' : 3≤r) (hl : r≤l) (hd : r-1∣p-1)
    (f : Fin k ↪o ℕ) (hf : ∀ i, p<f i ∧ f i≤q ∧ (f i).Prime)
    (ht : mult r q<2*a r)
    (hx : (mult r q-a r)^2≤k*a r ∨
      (∃ s j : ℕ, s.Prime ∧ s^j∣a r ∧ mult r q<a r+(k+1)/2*s^j) ∨
      (∃ S : ℕ, S∣a r ∧ (∀ i, S.Coprime (a (f i))) ∧ mult r q<a r+k*S)) :
    Bad (r*p) ∧ Earlier n := by
  apply h.row_descent hr hr' hl hd
  by_contra! hh
  have h₀ : 1*a r< mult r p := by omega
  have h₁ := h.monotone hl (Nat.sub_le p 1) h.order.le le_rfl
  rcases hx with hx|⟨s,j,hs,hj,hx⟩|⟨S,hS,hc,hx⟩
  · have := h.steps hl h₀ ht f hf
    rw [one_mul] at this;omega
  · have := h.prime_cost hl h₀ ht f hf hs hj
    rw [one_mul] at this;omega
  have := h.coprime_cost hl h₀ ht f hf hS hc
  rw [one_mul] at this;omega

end Aligned
end A211384Reflect19
#print axioms A211384Reflect19.Aligned.prime_cost
#print axioms A211384Reflect19.Aligned.coprime_cost
#print axioms A211384Reflect19.Aligned.descent_at_q
