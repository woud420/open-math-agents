import A211384GreedyFive

/-!
# Read individual terms from the verified checkpoints above the half table
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

def readTerm (n : ℕ) :=
  if n≤2500000 then table5 n
  else if n≤4000000 then
    let j := (n-2000000)/500
    advance hint5 table5 (2000000+500*j) (seed j) (n%500)
  else
    let j := (n-4000000)/500
    advance hint5 table5 (4000000+500*j) (seed5 j) (n%500)

theorem readTerm_eq {n : ℕ} (hn : 0<n) (hu : n≤5000000) (hv : readTerm n≠0) :
    readTerm n=a n := by
  unfold readTerm at hv ⊢
  split at hv
  next h => rw [if_pos h]; exact table_eq n hn h
  next h =>
    rw [if_neg h]
    split at hv
    next he =>
      rw [if_pos he]
      let j := (n-2000000)/500
      have hj : 2000000+500*j+n%500=n := by unfold j;omega
      have hc := (advance_sound table_eq (by decide) (by decide) (by unfold j at *;omega)
        (by unfold j at *;omega) (seed_eq j (by unfold j;omega)) hv).1
      rw [hj] at hc
      exact hc
    next he =>
      rw [if_neg he]
      let j := (n-4000000)/500
      have hj : 4000000+500*j+n%500=n := by unfold j;omega
      have hc := (advance_sound table_eq (by decide) (by decide) (by unfold j at *;omega)
        (by unfold j at *;omega) (seed5_eq j (by unfold j;omega)) hv).1
      rw [hj] at hc
      exact hc

def exponent (p : ℕ) := if p=2 then 8 else if p≤131 then 3 else 2

def witnessAt (p x e d : ℕ) : Bool :=
  0<e && 0<d && d≤2500000 && (p^e-1)%d==0 && x.gcd (table5 d) != 1

def goodRow (p : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  let n := p^exponent p
  let x := readTerm n
  0<n && n≤5000000 && x != 0 && l.all (fun w => witnessAt p x w.1 w.2)

theorem blocks {p k e d : ℕ} (hp : p.Prime) (hu : Bad (p^k))
    {l : List (ℕ × ℕ)} (h : goodRow p l=true) (hw : (e,d)∈l) :
    ¬e∣k := by
  simp only [goodRow,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true] at h
  obtain ⟨⟨⟨hn,hn'⟩,hv⟩,ha⟩ := h
  have h₀ := ha _ hw
  simp only [witnessAt,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at h₀
  obtain ⟨⟨⟨⟨_,hd⟩,hd'⟩,hm⟩,hc⟩ := h₀
  rw [readTerm_eq hn hn' hv,table_eq _ hd hd'] at hc
  have h₁ : exponent p≤k := by
    by_contra! he
    exact bounded _ ((Nat.pow_le_pow_right hp.pos he.le).trans hn') hu
  intro he
  have h₂ := (Nat.dvd_of_mod_eq_zero hm).trans (Nat.pow_sub_one_dvd_pow_sub_one p he)
  have h₃ : (a (p^k)).Coprime (a (p^k-1)) := by rw [hu.2.2.2.2];simp
  exact hc (((h₃.of_dvd_left (term_dvd (pow_dvd_pow _ h₁))).of_dvd_right
    (term_dvd h₂)).gcd_eq_one)

#print axioms readTerm_eq
#print axioms blocks
end A211384GreedyTable.Fifth
