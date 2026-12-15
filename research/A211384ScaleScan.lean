import A211384ScaleWitnesses
import A211384ScalePowerFloor

/-!
# Unaligned descent through 30,000 with an unbounded outside prime

For each 26≤d≤30000 there is an index 2 ≤ i ≤ d with a(i) prime and
either the increment G at d is one or a(i)G>a(d). Consequently
a(dp)G>a(p)a(d) for every prime p>d if G>1.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 100000000
set_option maxRecDepth 48000

private def pick (d : ℕ) : ℕ :=
  if d<43 then 23 else if d<109 then 43 else if d<139 then 109 else
  if d<281 then 139 else if d<613 then 281 else if d<941 then 613 else
  if d<1579 then 941 else if d<2797 then 1579 else if d<4969 then 2797 else
  if d<7247 then 4969 else if d<10181 then 7247 else if d<16069 then 10181 else
  if d<22613 then 16069 else 22613

private def good (d : ℕ) : Bool :=
  let i := pick d
  let g := table5 d-table5 (d-1)
  decide (g=1) || (decide (2 ≤ i ∧ i ≤ d) && Lucas.primeRow i &&
    decide (table5 d<table5 i*g))

private theorem part0 : ∀ x : Fin 975, good (26+x.val)=true := by decide +kernel
private theorem part1 : ∀ x : Fin 1000, good (1001+x.val)=true := by decide +kernel
private theorem part2 : ∀ x : Fin 1000, good (2001+x.val)=true := by decide +kernel
private theorem part3 : ∀ x : Fin 1000, good (3001+x.val)=true := by decide +kernel
private theorem part4 : ∀ x : Fin 1000, good (4001+x.val)=true := by decide +kernel
private theorem part5 : ∀ x : Fin 1000, good (5001+x.val)=true := by decide +kernel
private theorem part6 : ∀ x : Fin 1000, good (6001+x.val)=true := by decide +kernel
private theorem part7 : ∀ x : Fin 1000, good (7001+x.val)=true := by decide +kernel
private theorem part8 : ∀ x : Fin 1000, good (8001+x.val)=true := by decide +kernel
private theorem part9 : ∀ x : Fin 1000, good (9001+x.val)=true := by decide +kernel
private theorem part10 : ∀ x : Fin 1000, good (10001+x.val)=true := by decide +kernel
private theorem part11 : ∀ x : Fin 1000, good (11001+x.val)=true := by decide +kernel
private theorem part12 : ∀ x : Fin 1000, good (12001+x.val)=true := by decide +kernel
private theorem part13 : ∀ x : Fin 1000, good (13001+x.val)=true := by decide +kernel
private theorem part14 : ∀ x : Fin 1000, good (14001+x.val)=true := by decide +kernel
private theorem part15 : ∀ x : Fin 1000, good (15001+x.val)=true := by decide +kernel
private theorem part16 : ∀ x : Fin 1000, good (16001+x.val)=true := by decide +kernel
private theorem part17 : ∀ x : Fin 1000, good (17001+x.val)=true := by decide +kernel
private theorem part18 : ∀ x : Fin 1000, good (18001+x.val)=true := by decide +kernel
private theorem part19 : ∀ x : Fin 1000, good (19001+x.val)=true := by decide +kernel
private theorem part20 : ∀ x : Fin 1000, good (20001+x.val)=true := by decide +kernel
private theorem part21 : ∀ x : Fin 1000, good (21001+x.val)=true := by decide +kernel
private theorem part22 : ∀ x : Fin 1000, good (22001+x.val)=true := by decide +kernel
private theorem part23 : ∀ x : Fin 1000, good (23001+x.val)=true := by decide +kernel
private theorem part24 : ∀ x : Fin 1000, good (24001+x.val)=true := by decide +kernel
private theorem part25 : ∀ x : Fin 1000, good (25001+x.val)=true := by decide +kernel
private theorem part26 : ∀ x : Fin 1000, good (26001+x.val)=true := by decide +kernel
private theorem part27 : ∀ x : Fin 1000, good (27001+x.val)=true := by decide +kernel
private theorem part28 : ∀ x : Fin 1000, good (28001+x.val)=true := by decide +kernel
private theorem part29 : ∀ x : Fin 1000, good (29001+x.val)=true := by decide +kernel

private theorem use_part {m n d : ℕ} (h : ∀ x : Fin n, good (m+x.val)=true)
    (hm : m≤d) (hn : d<m+n) : good d=true := by
  have h₀ := h ⟨d-m,by omega⟩
  change good (m+(d-m))=true at h₀
  rwa [Nat.add_sub_of_le hm] at h₀

private theorem check (d : ℕ) (hd : 26≤d) (hs : d≤30000) : good d=true := by
  by_cases h0 : d<1001
  · exact use_part part0 (by omega) h0
  by_cases h1 : d<2001
  · exact use_part part1 (by omega) h1
  by_cases h2 : d<3001
  · exact use_part part2 (by omega) h2
  by_cases h3 : d<4001
  · exact use_part part3 (by omega) h3
  by_cases h4 : d<5001
  · exact use_part part4 (by omega) h4
  by_cases h5 : d<6001
  · exact use_part part5 (by omega) h5
  by_cases h6 : d<7001
  · exact use_part part6 (by omega) h6
  by_cases h7 : d<8001
  · exact use_part part7 (by omega) h7
  by_cases h8 : d<9001
  · exact use_part part8 (by omega) h8
  by_cases h9 : d<10001
  · exact use_part part9 (by omega) h9
  by_cases h10 : d<11001
  · exact use_part part10 (by omega) h10
  by_cases h11 : d<12001
  · exact use_part part11 (by omega) h11
  by_cases h12 : d<13001
  · exact use_part part12 (by omega) h12
  by_cases h13 : d<14001
  · exact use_part part13 (by omega) h13
  by_cases h14 : d<15001
  · exact use_part part14 (by omega) h14
  by_cases h15 : d<16001
  · exact use_part part15 (by omega) h15
  by_cases h16 : d<17001
  · exact use_part part16 (by omega) h16
  by_cases h17 : d<18001
  · exact use_part part17 (by omega) h17
  by_cases h18 : d<19001
  · exact use_part part18 (by omega) h18
  by_cases h19 : d<20001
  · exact use_part part19 (by omega) h19
  by_cases h20 : d<21001
  · exact use_part part20 (by omega) h20
  by_cases h21 : d<22001
  · exact use_part part21 (by omega) h21
  by_cases h22 : d<23001
  · exact use_part part22 (by omega) h22
  by_cases h23 : d<24001
  · exact use_part part23 (by omega) h23
  by_cases h24 : d<25001
  · exact use_part part24 (by omega) h24
  by_cases h25 : d<26001
  · exact use_part part25 (by omega) h25
  by_cases h26 : d<27001
  · exact use_part part26 (by omega) h26
  by_cases h27 : d<28001
  · exact use_part part27 (by omega) h27
  by_cases h28 : d<29001
  · exact use_part part28 (by omega) h28
  exact use_part part29 (by omega) (by omega)

theorem finite_floor {d p : ℕ} (hd : 26≤d) (hs : d≤30000)
    (hp : p.Prime) (hl : d<p) (hg : 1<a d-a (d-1)) :
    a d < mult d p*(a d-a (d-1)) := by
  have h := check d hd hs
  unfold good at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    table_eq d (by omega) (by omega),table_eq (d-1) (by omega) (by omega)] at h
  obtain h|⟨⟨⟨hi,hi'⟩,hr⟩,ht⟩ := h
  · omega
  have h₀ := Lucas.row_prime hr
  rw [table_eq (pick d) (by omega) (by omega)] at h₀ ht
  have h₁ := preceding_floor hi (by omega) hp (by omega) hi' h₀
    (show a (pick d)^1∣a (pick d) by simp)
  rw [pow_one] at h₁
  exact ht.trans_le (Nat.mul_le_mul_right _ (by omega))

theorem finite_unaligned {d p h C : ℕ} (hu : Bad (d*p)) (hd : 26≤d)
    (hs : d≤30000) (hc : ¬d.Prime) (hp : p.Prime) (hl : d<p)
    (hy : h∣a (d-1)) (hz : h∣a (p-1)) (hn : h∣a (d*p-1))
    (hc' : 0<C) (hv : a d∣C*mult d p)
    (hw : C*mult d p*(a d-a (d-1))<a d*(C+h)) :
    Bad d ∧ Earlier (d*p) := by
  have h₀ := (offset_split hu (by omega) (by omega) hp hy hz hn hc' hv).resolve_right hw.not_ge
  have h₁ := increasing (by omega : d-1<d)
  have h₂ : a d=a (d-1)+1 := by
    by_contra! h
    exact h₀.not_gt (finite_floor hd hs hp hl (by omega))
  have h₃ : Bad d := ⟨by omega,hc,by omega,by omega,h₂⟩
  have h₄ : d<d*p := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (by omega : 0<d)
  exact ⟨h₃,d,h₄,h₃⟩

end A211384Global
#print axioms A211384Global.finite_floor
#print axioms A211384Global.finite_unaligned
