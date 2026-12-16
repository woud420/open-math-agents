import A211384UniversalEvenShape
import A211384UniversalRows167A
import A211384UniversalRows167B
import A211384UniversalRows167C
import A211384UniversalRows167D
import A211384UniversalRows167E
import A211384UniversalRows127A
import A211384UniversalRows127B
import A211384UniversalRows127C
import A211384UniversalRows73
import A211384UniversalRows59A
import A211384UniversalRows59B
import A211384UniversalPure

/-!
# A prime above 190 on one side of every counterexample

For the previously known odd families, the even index must have a prime
above 137. It can therefore enter the finite sieve at that prime. The
new families use all states, including the initial state one.
-/
namespace A211384Universal
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384GreedyTable.Fifth Neighbour
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000

variable {o e c p k : ℕ}

private theorem separated {s : ℕ} (hx : ∀ q : ℕ, q.Prime → q∣c → q≤137)
    (hp : p.Prime) (hl : p≤137) (ho : ¬2∣c*p^s) (he : 2∣e)
    (ho' : 5000000≤c*p^s) (he' : 5000000≤e)
    (ha : (a (c*p^s)).Coprime (a e)) (hi : c*p^s+1=e ∨ e+1=c*p^s) :
    Large 137 e := by
  apply (opposite137 ho he ho' he' ha hi).resolve_left
  rintro ⟨q,hq,hd,h⟩
  rcases hq.dvd_mul.mp hd with h'|h'
  · exact h.not_ge (hx q hq h')
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h')
  omega

private theorem old (hp : (c,p)∈[(7,127),(17,127),(67,127),(97,127),(103,127),
    (721,127),(1751,127),(17,73),(41,73),(113,109),(101,59)]) (hk : 3≤k)
    (ha : (a (c*p^k)).Coprime (a e)) (hl : 5000000≤e)
    (hs : Smooth 190 e) (hb : Large 137 e) (hi : c*p^k+1=e ∨ e+1=c*p^k) : False := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  rw [hj,pow_add,←mul_assoc] at ha hi
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases hi with hi|hi
    · exact row7x127p3.exclude (k:=j) (by simpa using hi) ha hl hs hb
    exact row7x127m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs hb
  · rcases hi with hi|hi
    · exact row17x127p3.exclude (k:=j) (by simpa using hi) ha hl hs hb
    exact row17x127m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs hb
  · rcases hi with hi|hi
    · exact row67x127p3.exclude (k:=j) (by simpa using hi) ha hl hs hb
    exact row67x127m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs hb
  · rcases hi with hi|hi
    · exact row97x127p3.exclude (k:=j) (by simpa using hi) ha hl hs hb
    exact row97x127m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs hb
  · rcases hi with hi|hi
    · exact row103x127p3.exclude (k:=j) (by simpa using hi) ha hl hs hb
    exact row103x127m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs hb
  · rcases hi with hi|hi
    · exact row721x127p3.exclude (k:=j) (by simpa using hi) ha hl hs hb
    exact row721x127m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs hb
  · rcases hi with hi|hi
    · exact row1751x127p3.exclude (k:=j) (by simpa using hi) ha hl hs hb
    exact row1751x127m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs hb
  · rcases hi with hi|hi
    · exact row17x73p3.exclude (k:=j) (by simpa using hi) ha hl hs hb
    exact row17x73m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs hb
  · rcases hi with hi|hi
    · exact row41x73p3.exclude (k:=j) (by simpa using hi) ha hl hs hb
    exact row41x73m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs hb
  · rcases hi with hi|hi
    · exact row113x109p3.exclude (k:=j) (by simpa using hi) ha hl hs hb
    exact row113x109m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs hb
  · rcases hi with hi|hi
    · exact row101x59p3.exclude (k:=j) (by simpa using hi) ha hl hs hb
    exact row101x59m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs hb

private theorem new139 (hk : 3≤k)
    (ha : (a (139*59^k)).Coprime (a e)) (hl : 5000000≤e)
    (hs : Smooth 190 e) (hi : 139*59^k+1=e ∨ e+1=139*59^k) : False := by
  let j := (k-3)/2
  rcases (show k=3+2*j ∨ k=4+2*j by unfold j;omega) with h|h
  · rw [h,pow_add,←mul_assoc,pow_mul] at ha hi
    rcases hi with hi|hi
    · exact row139x59p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row139x59m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  rw [h,pow_add,←mul_assoc,pow_mul] at ha hi
  rcases hi with hi|hi
  · exact row139x59p4.exclude (k:=j) (by simpa using hi) ha hl hs
  exact row139x59m4.exclude (k:=j) (by simpa using hi.symm) ha hl hs

private theorem new157 (hk : 3≤k)
    (ha : (a (157*127^k)).Coprime (a e)) (hl : 5000000≤e)
    (hs : Smooth 190 e) (hi : 157*127^k+1=e ∨ e+1=157*127^k) : False := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  rw [hj,pow_add,←mul_assoc] at ha hi
  rcases hi with hi|hi
  · exact row157x127p3.exclude (k:=j) (by simpa using hi) ha hl hs
  exact row157x127m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs

private theorem new163 (hk : 3≤k)
    (ha : (a (163*127^k)).Coprime (a e)) (hl : 5000000≤e)
    (hs : Smooth 190 e) (hi : 163*127^k+1=e ∨ e+1=163*127^k) : False := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  rw [hj,pow_add,←mul_assoc] at ha hi
  rcases hi with hi|hi
  · exact row163x127p3.exclude (k:=j) (by simpa using hi) ha hl hs
  exact row163x127m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs

private theorem new1141 (hk : 3≤k)
    (ha : (a (1141*127^k)).Coprime (a e)) (hl : 5000000≤e)
    (hs : Smooth 190 e) (hi : 1141*127^k+1=e ∨ e+1=1141*127^k) : False := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  rw [hj,pow_add,←mul_assoc] at ha hi
  rcases hi with hi|hi
  · exact row1141x127p3.exclude (k:=j) (by simpa using hi) ha hl hs
  exact row1141x127m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs

private theorem mixed (hp : p∈bases) (hc : c∈partners p) (hk : 3≤k)
    (ho : ¬2∣c*p^k) (he : 2∣e) (ho' : 5000000≤c*p^k) (he' : 5000000≤e)
    (ha : (a (c*p^k)).Coprime (a e)) (hs : Smooth 190 e)
    (hi : c*p^k+1=e ∨ e+1=c*p^k) : False := by
  by_cases h : c=139 ∧ p=59
  · obtain ⟨rfl,rfl⟩ := h; exact new139 hk ha he' hs hi
  by_cases h' : c=157 ∧ p=127
  · obtain ⟨rfl,rfl⟩ := h'; exact new157 hk ha he' hs hi
  by_cases h₃ : c=163 ∧ p=127
  · obtain ⟨rfl,rfl⟩ := h₃; exact new163 hk ha he' hs hi
  by_cases h₄ : c=1141 ∧ p=127
  · obtain ⟨rfl,rfl⟩ := h₄; exact new1141 hk ha he' hs hi
  have hm : (c,p)∈[(7,127),(17,127),(67,127),(97,127),(103,127),
      (721,127),(1751,127),(17,73),(41,73),(113,109),(101,59)] := by
    simp [bases] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> simp [partners] at hc ⊢ <;> omega
  apply old hm hk ha he' hs _ hi
  refine separated ?_ ?_ ?_ ho he ho' he' ha hi
  · intro q hq hd
    have hq' := hq.two_le
    have hh : c≤137 ∨ c=721 ∨ c=1751 := by simp at hm;omega
    rcases hh with hh|rfl|rfl
    · exact (Nat.le_of_dvd (by simp at hm;omega) hd).trans hh
    · rw [show 721=7*103 by decide] at hd
      rcases hq.dvd_mul.mp hd with h|h <;> exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    rw [show 1751=17*103 by decide] at hd
    rcases hq.dvd_mul.mp hd with h|h <;> exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  · simp [bases] at hp;rcases hp with rfl|rfl|rfl|rfl <;> decide
  simp [bases] at hp;omega


private theorem mixed_even (hc : c∈partners167) (hk : 3≤k)
    (ha : (a (2*c*167^k)).Coprime (a o)) (hl : 5000000≤o)
    (hs : Smooth 190 o) (hi : 2*c*167^k+1=o ∨ o+1=2*c*167^k) : False := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  rw [hj,pow_add,←mul_assoc] at ha hi
  simp [partners167] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hi with hi|hi
    · exact row2x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row2x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row14x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row14x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row82x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row82x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row106x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row106x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row122x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row122x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row134x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row134x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row202x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row202x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row362x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row362x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row2534x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row2534x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row7102x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row7102x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row8282x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row8282x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row12322x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row12322x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row14842x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row14842x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row19186x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row19186x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row20402x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row20402x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs
  · rcases hi with hi|hi
    · exact row24254x167p3.exclude (k:=j) (by simpa using hi) ha hl hs
    exact row24254x167m3.exclude (k:=j) (by simpa using hi.symm) ha hl hs

theorem opposite190 (ho : ¬2∣o) (he : 2∣e)
    (ho' : 5000000≤o) (he' : 5000000≤e)
    (ha : (a o).Coprime (a e)) (hi : o+1=e ∨ e+1=o) :
    Large 190 o ∨ Large 190 e := by
  by_cases hg : 2∣a e
  · by_cases hs : Smooth 190 o
    · right
      apply large_iff.mpr
      intro hs'
      have h : (a o).Coprime 6 := by
        rw [show 6=2*3 by decide]
        exact (ha.of_dvd_right hg).mul_right (ha.of_dvd_right (even_three he))
      obtain ⟨p,hp,c,hc,k,hk,hm⟩ := force_shape ho' ho hs h hs' hi
      subst o
      rcases hc with rfl|hc
      · rw [one_mul] at ho' ha hi
        exact pure190 hp hk ho' hs' ha hi
      exact mixed hp hc hk ho he ho' he' ha hs' hi
    exact .inl (large_iff.mpr hs)
  by_cases hs : Smooth 190 o
  · right
    apply large_iff.mpr
    intro hs'
    have hx := (Nat.prime_two.coprime_iff_not_dvd.mpr hg).symm
    obtain ⟨c,hc,k,hk,hm⟩ := even_shape he' he hs' hx hs hi.symm
    subst e
    exact mixed_even hc hk ha.symm ho' hs hi.symm
  exact .inl (large_iff.mpr hs)

theorem large_pair190 {n : ℕ} (hu : Bad n) : Large 190 n ∨ Large 190 (n-1) := by
  have h₀ : 5000000<n := lt_of_not_ge fun h => bounded _ h hu
  have h₁ : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
  by_cases h : 2∣n
  · exact (opposite190 (by omega) h (by omega) (by omega) h₁.symm (by omega)).symm
  exact opposite190 h (by omega) (by omega) (by omega) h₁ (by omega)

end A211384Universal
#print axioms A211384Universal.large_pair190
