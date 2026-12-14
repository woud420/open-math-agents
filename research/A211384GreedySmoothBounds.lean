import A211384GreedySmoothTables

/-!
# Three absolute bounds from small prime factors of an index
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

theorem smooth_bound {b c g s t z : ℕ} {P S D : List ℕ}
    (hp : ∀ i : Fin (b+1), i.val.Prime → ¬2∣i.val → i.val∈P)
    (he : closed P S D=true) (hv : checks c g D=true)
    (hb : (S.all fun i => i≤z)=true) (hs : s∈S)
    (ht : 0<t) (ho : ¬2∣t) (hm : Smooth b t)
    (ha : (a (c*(s*t))).Coprime g) : s*t≤z := by
  have hf (p : ℕ) (h : p.Prime) (h' : p∣t) : p∈P :=
    hp ⟨p,Nat.lt_succ_of_le (hm p h h')⟩ h (fun h₂ => ho (h₂.trans h'))
  have hw := closure he ht hs hf (avoid hv ha)
  exact of_decide_eq_true ((List.all_eq_true.mp hb) _ hw)

theorem bound41 {n : ℕ} (hn : n%4=3) (hm : Smooth 41 n)
    (ha : (a n).Coprime 3) : n≤4890467 := by
  obtain ⟨p,hp,hv,h₃⟩ := prime_three hn
  have hs : p∈states41 := init41 ⟨p,Nat.lt_succ_of_le (hm p hp hv)⟩ hp h₃
  obtain ⟨t,ht⟩ := hv
  have ht' : 0<t := Nat.pos_of_mul_pos_left (by omega : 0<p*t)
  have hn' : t∣n := by rw [ht];exact dvd_mul_left ..
  rw [ht]
  exact smooth_bound primes_ok41 closes41 checks41 small41 hs ht'
    (fun h => (show ¬2∣n by omega) (h.trans hn')) (hm.of_dvd hn') (by rwa [one_mul,←ht])

theorem bound53 {n : ℕ} (hn : 0<n) (ho : ¬2∣n) (hm : Smooth 53 n)
    (ha : (a n).Coprime 6) : n≤3010867 := by
  simpa only [one_mul] using smooth_bound primes_ok53 closes53 checks53 small53
    (show 1∈states53 by decide) hn ho hm (by simpa only [one_mul] using ha)

theorem bound131 {n : ℕ} (hn : 0<n) (ho : ¬2∣n) (hm : Smooth 131 n)
    (ha : (a (2*n)).Coprime 2) : n≤324761 := by
  simpa only [one_mul] using smooth_bound primes_ok131 closes131 checks131 small131
    (show 1∈states131 by decide) hn ho hm (by simpa only [one_mul] using ha)

#print axioms bound41
#print axioms bound53
#print axioms bound131
end A211384GreedyTable.Fifth
