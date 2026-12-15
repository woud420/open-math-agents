import A211384GlobalTight

/-!
# Classification of all possible deficits at two odd primes

For p<q dividing opposite sides of a bad step let G=gcd(a(p−1),a(q−1)).
Any positive deficit (k−l)−(U−V) is accounted for in the tables below.
In particular only G=18,27 remain above fifteen, with just three triples.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Adjacent
set_option maxHeartbeats 10000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 20000

def predecessorGcd (p q : ℕ) := (a (p-1)).gcd (a (q-1))

def forwardList : List (ℕ × ℕ × ℕ) :=
  [(3,5,4),(3,9,7),(3,11,10),(3,13,10),(3,15,10),(3,15,13),
   (3,17,13),(3,17,16),(3,29,28),
   (6,9,7),(6,15,13),(6,17,13),
   (9,11,10),(9,13,10),(9,15,10),(9,29,28),
   (12,15,13),(12,17,13),
   (15,17,16),
   (27,29,28)]

def reverseList : List (ℕ × ℕ × ℕ) :=
  [(3,3,2),(3,7,5),(3,9,8),(3,11,8),(3,13,11),(3,15,11),
   (3,15,14),(3,17,14),(3,19,17),(3,27,26),
   (6,7,5),(6,13,11),(6,15,11),(6,19,17),
   (9,9,8),(9,11,8),(9,19,17),(9,27,26),
   (12,13,11),(12,15,11),
   (15,15,14),(15,17,14),
   (18,19,17),
   (27,27,26)]

set_option maxHeartbeats 100000000 in
private theorem forward_check :
    ∀ d : Fin 30, d.val%2=1 →
    ∀ j : Fin 30, j.val<d.val → lower d.val<j.val →
    ∀ g : Fin 31, 3∣g.val → g.val∣j.val-1 →
    (g.val,d.val,j.val) ∈ forwardList := by decide +kernel

set_option maxHeartbeats 100000000 in
private theorem reverse_check :
    ∀ d : Fin 30, d.val%2=1 →
    ∀ j : Fin 30, j.val<d.val → lower d.val<j.val →
    ∀ g : Fin 31, 3∣g.val → g.val∣j.val+1 →
    (g.val,d.val,j.val) ∈ reverseList := by decide +kernel

private theorem odd_pair {p q k l n : ℕ} (hp : 3≤p) (hpq : p<q)
    (hp' : p.Prime) (hq' : q.Prime)
    (hn : 1<n) (he : (n=k*p ∧ n-1=l*q) ∨ (n-1=k*p ∧ n=l*q)) (hk : l<k) :
    p+1<q ∧ (k-l)%2=1 ∧ 3∣predecessorGcd p q ∧ 3≤predecessorGcd p q := by
  obtain ⟨x,hx⟩ := hp'.odd_of_ne_two (by omega)
  obtain ⟨y,hy⟩ := hq'.odd_of_ne_two (by omega)
  have h₀ := congrArg (fun z => k*z) hx
  have h₁ := congrArg (fun z => l*z) hy
  rw [mul_add,mul_one,mul_left_comm] at h₀ h₁
  have h₂ : 3∣predecessorGcd p q := by
    rw [show 3=a 2 by decide +kernel]
    exact Nat.dvd_gcd (term_dvd (by omega)) (term_dvd (by omega))
  have h₃ : 0<predecessorGcd p q := Nat.gcd_pos_of_pos_left _ (pos _ (by omega))
  exact ⟨by omega,by omega,h₂,Nat.le_of_dvd h₃ h₂⟩

theorem forward_deficit {p q k l n U V : ℕ} (hp : 3≤p) (hpq : p<q)
    (hp' : p.Prime) (hq' : q.Prime) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hn : n=k*p) (hn' : n-1=l*q)
    (h : U<V+(k-l)) :
    (predecessorGcd p q,k-l,U-V) ∈ forwardList := by
  have h₀ : V<U := quotient_gap (d:=0) (by omega) hpq hu ha hb (by simp)
  have h₁ : V+2≤U := by
    by_contra! hh
    have := any_alignment (by omega) hpq hu hn hn' ha hb (by omega)
    omega
  obtain ⟨_,ho,hg,_⟩ := odd_pair hp hpq hp' hq' hu.1 (.inl ⟨hn,hn'⟩) (by omega)
  have hd : k-l≤29 := by
    by_contra! hh
    have := forward_thirty_one (by omega) hpq hu ha hb hn hn' (by omega)
    omega
  have h₂ := (forward_tight (by omega) hpq hu ha hb hn hn' (by omega)).bound hd ho h₁
  have h₃ := residue (G:=predecessorGcd p q) hp (by omega) hp' hq' hu ha hb
    (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have h₄ := (Nat.modEq_iff_dvd' (show V+1≤U by omega)).mp h₃.symm
  have := Nat.le_of_dvd (by omega : 0<U-(V+1)) h₄
  exact forward_check ⟨k-l,by omega⟩ ho ⟨U-V,by omega⟩ (by dsimp;omega) h₂
    ⟨predecessorGcd p q,by omega⟩ hg (by dsimp;rw [Nat.sub_sub];exact h₄)

theorem reverse_deficit {p q k l n U V : ℕ} (hp : 3≤p) (hpq : p<q)
    (hp' : p.Prime) (hq' : q.Prime) (hu : Bad n)
    (ha : a (n-1)=a p*U) (hb : a n=a q*V) (hn : n-1=k*p) (hn' : n=l*q)
    (h : U<V+(k-l)) :
    (predecessorGcd p q,k-l,U-V) ∈ reverseList := by
  have h₀ : V≤U := by
    have h₂ := Nat.pos_of_mul_pos_left (show 0<a q*V by
      rw [←hb];exact pos _ (by have := hu.1;omega))
    have := Nat.mul_lt_mul_of_pos_right (increasing hpq) h₂
    have := hu.2.2.2.2
    exact Nat.le_of_mul_le_mul_left (by omega : a p*V≤a p*U) (pos _ (by omega))
  obtain ⟨hpq',ho,hg,hg'⟩ := odd_pair hp hpq hp' hq' hu.1 (.inr ⟨hn,hn'⟩) (by omega)
  have hd : k-l≤29 := by
    by_contra! hh
    have := reverse_thirty_one (by omega) hpq hu ha hb hn hn' (by omega)
    omega
  have h₃ := residue (G:=predecessorGcd p q) (by omega) hp hq' hp' hu hb ha
    (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
  have h₄ := (Nat.modEq_iff_dvd' (show V≤U+1 by omega)).mp h₃
  have := Nat.le_of_dvd (by omega : 0<U+1-V) h₄
  have h₂ := (reverse_tight (by omega) hpq' hu ha hb hn hn' (by omega)).bound hd ho (by omega)
  exact reverse_check ⟨k-l,by omega⟩ ho ⟨U-V,by omega⟩ (by dsimp;omega) h₂
    ⟨predecessorGcd p q,by omega⟩ hg (by dsimp;rw [show U-V+1=U+1-V by omega];exact h₄)

#print axioms forward_deficit
#print axioms reverse_deficit
end A211384Global
