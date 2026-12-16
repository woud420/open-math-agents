import A211384UniversalShape

/-!
# A mixed power at unit distance from a smooth neighbour

The odd side ranges over x times a power of r. A row separates this
set from all remaining multiples of a fixed state on the even side.
The shifts i,j distinguish the two orders of the consecutive indices.
-/
namespace A211384Universal.Neighbour
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {x r i j k q s u m v d g l h n z : ℕ} {P S D T : List ℕ}

def noRoot (x r i j q : ℕ) : Bool :=
  decide (1 < q) && r^(q-1)%q == 1 &&
    (List.range (q-1)).all (fun k => (x*r^k+i)%q != j%q)

theorem noRoot_false (hd : q∣n) (hn : x*r^k+i=n+j) : ¬noRoot x r i j q = true := by
  simp only [noRoot,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,bne_iff_ne]
  rintro ⟨⟨h₀,h₁⟩,h₂⟩
  have hr : r^(q-1) ≡ 1 [MOD q] := h₁.trans (Nat.mod_eq_of_lt h₀).symm
  have h := ((hr.pow (k/(q-1))).mul_left (r^(k%(q-1)))).mul_left x
  rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at h
  have h₃ : x*r^k+i ≡ j [MOD q] := by rw [hn];simpa using hd.modEq_zero_nat.add_right j
  exact h₂ _ (List.mem_range.mpr (Nat.mod_lt _ (by omega))) ((h.add_right i).symm.trans h₃)

def roots (x r i j s g : ℕ) (P : List ℕ) : Bool :=
  (List.range 191).all fun q =>
    !A211384GreedyTable.prime q || P.contains q ||
      (decide (0<s*q ∧ s*q≤2500000) && (table5 (s*q)).gcd g != 1) || noRoot x r i j q

theorem root_support (hc : roots x r i j s g P=true) (hn : x*r^k+i=s*m+j)
    (ha : (a (s*m)).Coprime g) (hs : Smooth 190 (s*m)) (hq : q.Prime) (hd : q∣m) : q∈P := by
  have hd' := hd.trans (dvd_mul_left m s)
  have h₀ := hs q hq hd'
  have h₂ := List.all_eq_true.mp hc q (List.mem_range.mpr (by omega))
  rw [(A211384GreedyTable.prime_iff (by omega)).mpr hq] at h₂
  simp only [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq,
    bne_iff_ne] at h₂
  rcases h₂ with ((h|h)|⟨⟨hl,hu⟩,h⟩)|h
  · contradiction
  · exact h
  · rw [table_eq _ hl hu] at h
    exact (h (ha.of_dvd_left (term_dvd (Nat.mul_dvd_mul_left s hd))).gcd_eq_one).elim
  exact (noRoot_false hd' hn h).elim

def row (T : List ℕ) (x r i j s : ℕ) (entry : OrbitRow) : Bool :=
  let (v,b,X,Y) := entry
  X.contains (x%b) && Y.contains ((s*v)%b) &&
    (X.all fun y => X.contains ((y*r)%b)) &&
    (Y.all fun y => T.all fun q => !(skipped T v q) || Y.contains ((y*q)%b)) &&
    (X.all fun y => Y.all fun w => (y+i)%b != (w+j)%b)

def cover (s : ℕ) (S T : List ℕ) (L : List OrbitRow) : Bool :=
  S.all fun v => (s*v<5000000 && T.all fun q => !(skipped T v q)) || L.any fun t => t.1==v

private theorem closed_powers {X : List ℕ} {b : ℕ} (h : x%b∈X)
    (hx : ∀ y∈X,(y*r)%b∈X) : (x*r^k)%b∈X := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,←mul_assoc]
    simpa only [Nat.mod_mul_mod] using hx _ ih

private theorem closed_tail {Y : List ℕ} {b : ℕ} (h : (s*v)%b∈Y)
    (hy : ∀ y∈Y, ∀ q∈T, skipped T v q=true → (y*q)%b∈Y)
    (hu : 0<u) (hs : Supp T v u) : (s*(v*u))%b∈Y := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases he : u=1
    · rwa [he,mul_one]
    obtain ⟨q,hq,r,hr⟩ := Nat.exists_prime_and_dvd he
    have h₀ := hs q hq ⟨r,hr⟩
    have h₁ := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h₀).1
    have hr' : 0<r := Nat.pos_of_mul_pos_left (by omega : 0<q*r)
    have h₂ := ih r (by have := hq.two_le;nlinarith) hr'
      (fun w hw hd => hs w hw (hd.trans (by rw [hr];exact dvd_mul_left ..)))
    rw [hr,mul_comm q,←mul_assoc,←mul_assoc]
    simpa only [Nat.mod_mul_mod,mul_assoc] using hy _ h₂ _ h₁ h₀

private theorem impossible {X Y : List ℕ} {b : ℕ}
    (hr : row T x r i j s (v,b,X,Y)=true) (hu : 0<u) (hs : Supp T v u)
    (hn : x*r^k+i=s*(v*u)+j) : False := by
  simp only [row,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne] at hr
  obtain ⟨⟨⟨⟨hx,hy⟩,hp⟩,hq⟩,hh⟩ := hr
  have h₀ : (x*r^k)%b∈X := closed_powers hx hp
  have h₁ := closed_tail hy (T:=T)
    (fun y hy q hv h => (hq y hy q hv).resolve_left (by simp [h])) hu hs
  apply hh _ h₀ _ h₁
  rw [Nat.mod_add_mod,Nat.mod_add_mod,hn]

structure Ready (x r i j s g d l h : ℕ) (P S D T : List ℕ) (L : List OrbitRow) : Prop where
  roots_ok : roots x r i j s g P=true
  initial : 1∈S ∨ (s=2 ∧ (P.all fun p => p≤137 || S.contains p)=true)
  scale : 0<s ∧ x+i ≡ j [MOD s] ∧ r ≡ 1 [MOD s]
  check : checks s g D=true
  gate : gated P S D T=true
  cover_ok : cover s S T L=true
  rows : (L.all (row T x r i j s))=true
  divisor : 0<d ∧ d≤2500000 ∧ d∣x ∧ 0<l ∧ l≤2500000 ∧ l∣x ∧
    0<h ∧ h≤2500000 ∧ h∣x ∧ g∣(table5 d).lcm ((table5 l).lcm (table5 h))

theorem Ready.exclude {L : List OrbitRow} {e : ℕ}
    (h₀ : Ready x r i j s g d l h P S D T L) (hn : x*r^k+i=e+j)
    (ha : (a (x*r^k)).Coprime (a e)) (hl : 5000000≤e)
    (hs : Smooth 190 e) (hb : 1∈S ∨ Large 137 e) : False := by
  have hg : (a e).Coprime g := by
    obtain ⟨hd,hd',hd'',hl,hl',hl'',hh,hh',hh'',he⟩ := h₀.divisor
    rw [table_eq _ hd hd',table_eq _ hl hl',table_eq _ hh hh'] at he
    exact ha.symm.of_dvd_right (he.trans (Nat.lcm_dvd
      (term_dvd (dvd_mul_of_dvd_left hd'' _)) (Nat.lcm_dvd
      (term_dvd (dvd_mul_of_dvd_left hl'' _)) (term_dvd (dvd_mul_of_dvd_left hh'' _)))))
  obtain ⟨h₁,h₂,h₃⟩ := h₀.scale
  have h₄ := ((h₃.pow k).mul_left x).add_right i
  rw [one_pow,mul_one,hn] at h₄
  have h₅ : s∣e := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' j
    (by simpa using h₄.trans h₂))
  obtain ⟨m,rfl⟩ := h₅
  have hm := Nat.pos_of_mul_pos_left (show 0<s*m by omega)
  have hp (q : ℕ) := root_support (q:=q) h₀.roots_ok hn hg hs
  have h₆ : ∃ w∈S, w∣m := by
    by_cases hx : 1∈S
    · exact ⟨1,hx,one_dvd _⟩
    obtain ⟨hq,hw⟩ := h₀.initial.resolve_left hx
    obtain ⟨q,hq',hd,hb⟩ := hb.resolve_left hx
    have hd' := (hq'.dvd_mul.mp hd).resolve_left
      (fun h => hb.not_ge ((Nat.le_of_dvd h₁ h).trans (by omega)))
    have hq'' := List.all_eq_true.mp hw q (hp q hq' hd')
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hq''
    exact ⟨q,hq''.resolve_left hb.not_ge,hd'⟩
  obtain ⟨w,hw,t,ht⟩ := h₆
  obtain ⟨v,hv,u,hu,_,ht'⟩ := gated_tail h₀.gate hw
    (Nat.pos_of_mul_pos_left (show 0<w*t by omega))
    (fun q hq hd => hp q hq (hd.trans (by rw [ht];exact dvd_mul_left ..)))
    (by rw [←ht];exact avoid h₀.check hg)
  rw [←ht] at hu
  rw [hu] at hl hn
  have hc := List.all_eq_true.mp h₀.cover_ok v hv
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true',List.any_eq_true,beq_iff_eq] at hc
  rcases hc with ⟨hb,hw⟩|⟨⟨y,b,X,Y⟩,hx,hh⟩
  · obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by intro hh;rw [hh,mul_one] at hl;omega : u≠1)
    have h₆' := ht' q hq hd
    exact absurd h₆' (by rw [hw q (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h₆').1)];decide)
  change y=v at hh
  subst y
  exact impossible (List.all_eq_true.mp h₀.rows _ hx)
    (by by_contra! h;rw [show u=0 by omega] at hl;simp at hl) ht' hn

end A211384Universal.Neighbour
#print axioms A211384Universal.Neighbour.Ready.exclude
