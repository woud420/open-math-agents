import A211384GlobalMixed113
import A211384GlobalOddReduce
import A211384GlobalNeighbour113

/-!
# Both neighbours of every admissible 113-smooth odd index
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

private theorem pure113 {p k e : ℕ} (hp : p∈[59,73,109]) (hk : 3≤k)
    (ho : 5000000≤p^k) (he : Smooth 113 e) (ha : (a (p^k)).Coprime (a e))
    (hi : e=p^k-1 ∨ e=p^k+1) : False := by
  rcases hi with rfl|rfl
  · by_cases h : p=73
    · subst p
      exact pow73_sub hk ha
    have h₀ : p∈[59,109] := by simp at hp ⊢; tauto
    have h₁ : 4≤k := by
      by_contra! hh
      have h₂ : p≤109 := by simp at hp; omega
      have h₃ := Nat.pow_le_pow_left h₂ k
      have h₄ := h₃.trans (Nat.pow_le_pow_right (by decide : 0<109) (by omega : k≤3))
      omega
    exact large_iff.mp (large_sub113 h₀ h₁) he
  exact large_iff.mp (large_add113 hp hk) he

private theorem cases113 {p c k e : ℕ} (hp : p∈[59,73,109]) (hk : 3≤k)
    (hc : c=1 ∨ c∈allowed113 p)
    (ho : 5000000≤c*p^k) (he : 5000000≤e) (hs : Smooth 113 e)
    (ha : (a (c*p^k)).Coprime (a e)) (hi : e=c*p^k-1 ∨ e=c*p^k+1) : False := by
  rcases hc with rfl|hc
  · rw [one_mul] at ho ha hi
    exact pure113 hp hk ho hs ha hi
  simp at hp
  rcases hp with rfl|rfl|rfl
  · have hc' : c=101 := by simpa [allowed113] using hc
    subst c
    exact exclude101 hk he hs ha hi
  · exact exclude73 hk he hs (by simpa [allowed113] using hc) ha hi
  have hc' : c=113 := by simpa [allowed113] using hc
  subst c
  exact exclude113 hk he hs ha hi

theorem opposite113 {o e : ℕ} (hc : closed oddPrimes113 oddStates113 oddEnds113=true)
    (ho : ¬2∣o) (he : 2∣e) (ho' : 5000000≤o) (he' : 5000000≤e)
    (ha : (a o).Coprime (a e)) (hi : e=o-1 ∨ e=o+1) :
    Large 113 o ∨ Large 113 e := by
  by_cases hg : 2∣a e
  · by_cases hs : Smooth 113 o
    · right
      apply large_iff.mpr
      intro hs'
      have h : (a o).Coprime 6 := by
        rw [show 6=2*3 by decide]
        exact (ha.of_dvd_right hg).mul_right (ha.of_dvd_right (even_three he))
      obtain ⟨p,hp,k,c,hk,hc',hm⟩ := shape113 hc ho' ho hs h
      subst o
      exact cases113 hp hk hc' ho' he' hs' ha hi
    exact .inl (large_iff.mpr hs)
  exact .inr (large_weaken (by decide : 113≤131)
    (even_large he (by omega) (Nat.prime_two.coprime_iff_not_dvd.mpr hg).symm).2)

#print axioms opposite113
end A211384GreedyTable.Fifth
