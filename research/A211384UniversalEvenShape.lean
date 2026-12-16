import A211384UniversalShape

/-!
# The even side when its term is odd
-/
namespace A211384Universal
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384GreedyTable.Fifth
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000

def partners167 : List ℕ := [1,7,41,53,61,67,101,181,1267,3551,4141,6161,7421,9593,10201,12127]

private def primes : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,
    53,59,61,67,71,73,79,83,89,97,101,103,107,109,
    113,127,131,137,139,149,151,157,163,167,173,179,181]

private def states : List ℕ :=
  [1,5,7,13,35,41,43,47,53,61,65,67,73,89,
    101,103,149,167,169,173,181,235,329,445,611,793,865,905,
    949,1157,1169,1267,1313,1937,2209,2279,2353,2747,2867,2993,3551,3649,
    4087,4141,6109,6161,6335,6847,7421,7897,7921,8131,8851,9089,9593,10187,
    10201,10877,11189,11591,11765,12127,16867,17069,26969,27889,30227,39605,102973,103823,
    195223,211589,324761,593017,691547,1028887,1143449,1239307,1429357,1478117,1602031,1701229,1703567,1868563,
    2025209,2816789,5047909,35335363,99033839,115488349,171824129,206964269,267539177,284495689,338209903]

private def cuts : List ℕ :=
  [3,11,17,19,23,25,29,31,37,49,59,71,79,83,
    91,97,107,109,113,127,131,137,139,151,157,163,175,179,
    205,215,265,287,301,305,325,335,365,371,427,469,505,511,
    515,533,559,623,689,707,721,745,835,845,871,1043,1211,1339,
    1645,1681,1763,1849,1927,2021,2171,2173,2197,2249,2491,2501,2623,2809,
    2881,3055,3139,3149,3233,3431,3721,3827,3869,4183,4223,4343,4429,4453,
    4489,4525,4717,4747,4841,4891,5329,5353,5429,5459,5785,5963,6283,6407,
    6497,6767,6901,7003,7093,7181,7373,7439,7519,7783,7849,7943,8507,8989,
    9167,9169,9983,10309,10403,10553,10609,11041,11045,12191,12337,12629,13213,13261,
    14863,15041,15049,15347,15397,15463,16109,17201,17473,17819,18245,18281,18643,22201,
    24883,25181,25777,28717,28891,29929,30589,31313,32761,37105,37271,38909,40655,47437,
    53833,61957,71309,79417,80093,96473,118069,118157,132613,134749,134845,141401,151135,188783,
    350597,362891,372649,382157,392951,417667,418241,445957,458749,469103,481717,497207,508429,514865,
    539911,554429,621407,622261,642731,682529,704969,893951,1030301,1105729,1130089,4879681]

private theorem prime_ok : ∀ p : Fin 191, p.val.Prime → ¬2∣p.val → p.val∈primes :=
  by decide +kernel

private theorem gate : gated primes states cuts [167]=true := by decide +kernel

private theorem terms : checks 2 2 cuts=true := by decide +kernel

private def hard (n : ℕ) : Bool :=
  let y := n / n.gcd ((Nat.factorial 190)^3)
  y != 1 && y.gcd (Nat.factorial 190) == 1

private theorem hard_not_smooth {n : ℕ} (h : hard n=true) (hs : Smooth 190 n) : False := by
  simp only [hard,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h.1
  have hu := hs p hp (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)))
  have h₁ := Nat.dvd_gcd hd (Nat.dvd_factorial hp.pos hu)
  exact hp.not_dvd_one (h.2 ▸ h₁)

private theorem small : (states.all fun s =>
    2*s<5000000 || (hard (2*s+1) && hard (2*s-1)))=true := by decide +kernel

private theorem tails : (states.all fun s => !(skipped [167] s 167) ||
    partners167.contains (s/(167^2)))=true := by decide +kernel

theorem even_shape {o e : ℕ} (hl : 5000000≤e) (he : 2∣e)
    (hs : Smooth 190 e) (hg : (a e).Coprime 2)
    (ho : Smooth 190 o) (hi : e+1=o ∨ o+1=e) :
    ∃ c∈partners167, ∃ k : ℕ, 3≤k ∧ e=2*c*167^k := by
  have h₄ := (even_large he (by omega) hg).1
  obtain ⟨m,rfl⟩ := he
  have hp (p : ℕ) (hq : p.Prime) (hd : p∣m) : p∈primes :=
    prime_ok ⟨p,Nat.lt_succ_of_le (hs p hq (hd.trans (dvd_mul_left ..)))⟩ hq
      (fun h => (show ¬2∣m by omega) (h.trans hd))
  obtain ⟨v,hv,u,hu,_,ht⟩ := gated_tail gate (by decide : 1∈states)
    (by omega : 0 < m) hp (by rw [one_mul];exact avoid terms hg)
  rw [one_mul] at hu
  have hu' : 0<u := Nat.pos_of_mul_pos_left (by omega : 0<v*u)
  have hn : u≠1 := by
    intro h
    rw [h,mul_one] at hu
    have h₁ := List.all_eq_true.mp small v hv
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at h₁
    obtain ⟨hx,hy⟩ := h₁.resolve_left (by omega)
    rcases hi with hi|hi
    · exact hard_not_smooth hx (by rwa [←hu,hi])
    exact hard_not_smooth hy (by rwa [←hu,←hi,Nat.add_sub_cancel])
  have h₅ : ∀ q : ℕ,q.Prime → q∣u → q=167 := by
    intro q hq h
    simpa using List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (ht q hq h)).1
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  obtain rfl := h₅ p hp hd
  have h₀ := ht 167 hp hd
  have h₂ := List.all_eq_true.mp tails v hv
  simp only [Bool.or_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at h₂
  obtain ⟨j,hj⟩ := forced_power hu' h₅
  have hj' : j≠0 := fun h => hn (by rw [hj,h,pow_zero])
  have hd' : 167^2∣v := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h₀).2)
  refine ⟨v/(167^2),h₂.resolve_left (by simp [h₀]),2+j,by omega,?_⟩
  rw [pow_add,mul_assoc 2,←mul_assoc (v/_),Nat.div_mul_cancel hd',←hj,hu]

end A211384Universal
#print axioms A211384Universal.even_shape
