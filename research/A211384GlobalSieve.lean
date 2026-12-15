import A211384GreedySmoothTower

/-!
# Finite sieve retaining repeated prime factors
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

def skipped (T : List ℕ) (s p : ℕ) : Bool :=
  T.contains p && s%(p^2)==0

def gated (P S D T : List ℕ) : Bool :=
  P.all fun p =>
    let V := S.filter (fun x => x%p==0)
    let X := D.filter (fun d => d%p==0)
    S.all fun s => skipped T s p || V.contains (s*p) || X.any fun d => s*p%d==0

def Supp (T : List ℕ) (s t : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p∣t → skipped T s p=true

theorem gated_mul {P S D T : List ℕ} (h : gated P S D T=true)
    {p s : ℕ} (hs : s∈S) (hp : p∈P) (hd : ∀ d∈D, ¬d∣s*p) :
    skipped T s p=true ∨ s*p∈S := by
  simp only [gated,List.all_eq_true,Bool.or_eq_true,List.any_eq_true,List.contains_iff_mem,
    List.mem_filter] at h
  rcases h p hp s hs with (h|h)|⟨d,hh,h⟩
  · exact .inl h
  · exact .inr h.1
  exact False.elim (hd d hh.1 (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)))

theorem gated_tail {P S D T : List ℕ} (h : gated P S D T=true)
    {s m : ℕ} (hs : s∈S) (hm : 0<m)
    (hp : ∀ p : ℕ, p.Prime → p∣m → p∈P) (hd : ∀ d∈D, ¬d∣s*m) :
    ∃ v∈S, ∃ u : ℕ, s*m=v*u ∧ s∣v ∧ Supp T v u := by
  induction m using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases hu : Supp T s m
    · exact ⟨s,hs,m,rfl,dvd_rfl,hu⟩
    unfold Supp at hu
    push Not at hu
    obtain ⟨p,hq,hh,hne⟩ := hu
    have hp' := hp p hq hh
    obtain ⟨r,hr⟩ := hh
    rw [hr,←mul_assoc] at hd ⊢
    have hr' : 0<r := Nat.pos_of_mul_pos_left (by omega : 0<p*r)
    have hl : r<m := by have := hq.two_le; nlinarith
    have hs' := (gated_mul h hs hp' (fun d hh hd' => hd d hh (dvd_mul_of_dvd_left hd' _))).resolve_left hne
    obtain ⟨v,hv,u,he,hs'',hu⟩ := ih r hl hs' hr'
      (fun q hq hv => hp q hq (hv.trans (by rw [hr];exact dvd_mul_left ..))) hd
    exact ⟨v,hv,u,he,(dvd_mul_right ..).trans hs'',hu⟩

def all131 : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]

def Small131 (S D T : List ℕ) (g : ℕ) : Prop :=
  gated all131 S D T=true ∧ 2∈S ∧ checks 1 g D=true

theorem prime131 : ∀ i : Fin 132, i.val.Prime → i.val∈all131 := by decide +kernel

theorem even_tail {S D T : List ℕ} {g e : ℕ} (h : Small131 S D T g)
    (he : 0<e) (hh : 2∣e) (hs : Smooth 131 e) (hg : (a e).Coprime g) :
    ∃ v∈S, ∃ u : ℕ, e=v*u ∧ Supp T v u := by
  obtain ⟨m,hm⟩ := hh
  have hp (p : ℕ) (hq : p.Prime) (hd : p∣m) :=
    prime131 ⟨p,Nat.lt_succ_of_le (hs p hq (hd.trans (by rw [hm]; exact dvd_mul_left ..)))⟩ hq
  obtain ⟨v,hv,u,ht,_,hu⟩ := gated_tail h.1 h.2.1 (by omega : 0<m) hp
    (avoid (m:=2*m) h.2.2 (by rwa [one_mul,←hm]))
  exact ⟨v,hv,u,hm.trans ht,hu⟩

#print axioms even_tail
end A211384GreedyTable.Fifth
