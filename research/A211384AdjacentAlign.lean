import A211384AdjacentWidth

/-!
# Alignment from consecutive quotients at odd prime divisors

If the two index cofactors differ by at least three, there are
consecutive multiples of (q−p)/2 in [p−1,q−1) with a common
multiple below n. Their terms cannot fit inside the required width.
-/
namespace A211384Adjacent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem subpair {n p q l k : ℕ} (hp : 3≤p) (hpq : p<q)
    (hd : q%2=p%2) (hn : n=k*p) (hn' : n-1=l*q) (hk : l+3≤k) :
    ∃ h j b, p-1≤h ∧ h<j ∧ j<q-1 ∧ 0<b ∧ b<n ∧ h∣b ∧ j∣b := by
  let u := (q-p)/2
  have hu : 0<u := by unfold u;omega
  have ht : 2*u+p=q := by unfold u;omega
  have hl : p-2<l*u := by
    have h₁ := Nat.mul_le_mul_right p hk
    rw [add_mul,←hn] at h₁
    have h₂ : 2*(l*u)+l*p=n-1 := by
      rw [mul_left_comm,←mul_add,ht,←hn']
    omega
  let m := (p-2)/u+1
  have hm : 0<m := Nat.succ_pos _
  have hm' : m≤l := (Nat.div_lt_iff_lt_mul hu).mpr hl
  have h₁ := Nat.div_add_mod (p-2) u
  have h₂ := Nat.mod_lt (p-2) hu
  have h₃ : m*u=(u*((p-2)/u))+u := by
    unfold m
    rw [add_mul,one_mul,mul_comm ((p-2)/u)]
  have h₄ : (m+1)*u=m*u+u := by rw [add_mul,one_mul]
  have hn₀ : 0<n := by rw [hn];exact Nat.mul_pos (by omega) (by omega)
  have h₅ := Nat.mul_le_mul hm' (show (m+1)*u ≤ q by omega)
  refine ⟨m*u,(m+1)*u,m*((m+1)*u),by omega,by omega,by omega,
    Nat.mul_pos hm (by omega),lt_of_le_of_lt h₅ (by rw [←hn'];exact Nat.sub_lt hn₀ (by decide)),?_,dvd_mul_left ..⟩
  rw [mul_left_comm]
  exact dvd_mul_left ..

theorem alignment {n p q k l U V : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₀ : 3≤p) (hpq : p<q) (hu : Bad n) (hn : n=k*p) (hn' : n-1=l*q)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hc : U=V+1) :
    k=l+1 := by
  have h₀ := hp.eq_two_or_odd.resolve_left (by omega)
  have h₁ := hq.eq_two_or_odd.resolve_left (by omega)
  have h₂ : k%2≠l%2 := by
    have h₃ := congrArg (·%2) hn
    have h₄ := congrArg (·%2) hn'
    rw [Nat.mul_mod,h₀,mul_one,Nat.mod_mod] at h₃
    rw [Nat.mul_mod,h₁,mul_one,Nat.mod_mod] at h₄
    have := hu.1
    omega
  have h₅ : l<k := by
    by_contra! h
    have := Nat.mul_le_mul h hpq.le
    have := hu.1
    omega
  by_contra! h
  obtain ⟨x,y,b,hx,hy,hq',hb₀,hb₁,hd,he⟩ := subpair hp₀ hpq (by omega) hn hn' (by omega)
  have hh := consecutive hp hq hp₀ hpq hu ha hb hc
  have hv := Nat.pos_of_mul_pos_left (show 0<a q*V by rw [←hb];exact pos _ (by have := hu.1;omega))
  exact (inside (by omega : 2≤p) ha hx hy hb₀ hb₁ hd he hq'.le (.inr hq') (by omega)).ne hh

#print axioms subpair
#print axioms alignment
end A211384Adjacent
