import A211384ScaleScan
import A211384ScaleLongWitnesses

/-!
# Unaligned descent through 150,000 with no bound on the larger prime
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 80000000
set_option maxRecDepth 48000
set_option Elab.async false

private def marker (d : ℕ) : ℕ :=
  if d<35281 then 22613 else if d<48871 then 35281 else if d<65599 then 48871 else
  if d<72253 then 65599 else if d<106373 then 72253 else if d<118369 then 106373 else
  if d<143443 then 118369 else 143443

private def pass (d : ℕ) : Bool :=
  let i := marker d
  let g := table5 d-table5 (d-1)
  decide (g=1) || (decide (2 ≤ i ∧ i ≤ d) && LongLucas.primeRow i &&
    decide (table5 d<table5 i*g))

private def block (offset : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => block offset i && pass (offset+i+1)

private theorem block_ok {offset d n : ℕ} (h : block offset n=true)
    (ho : offset<d) (hn : d≤offset+n) : pass d=true := by
  induction n with
  | zero => omega
  | succ i ih =>
    rw [block,Bool.and_eq_true] at h
    by_cases he : d=offset+i+1
    · rw [he];exact h.2
    exact ih h.1 (by omega)

private theorem join {m n offset : ℕ} (h : block offset m=true)
    (h' : block (offset+m) n=true) : block offset (m+n)=true := by
  induction n with
  | zero => exact h
  | succ i ih =>
    rw [block,Bool.and_eq_true] at h'
    rw [←Nat.add_assoc,block,Bool.and_eq_true,←Nat.add_assoc]
    exact ⟨ih h'.1,h'.2⟩

private theorem run1000 : block 30000 1000=true := by
  decide +kernel
private theorem run2000 : block 30000 2000=true := by
  exact join (n:=1000) run1000 (by decide +kernel)
private theorem run3000 : block 30000 3000=true := by
  exact join (n:=1000) run2000 (by decide +kernel)
private theorem run4000 : block 30000 4000=true := by
  exact join (n:=1000) run3000 (by decide +kernel)
private theorem run5000 : block 30000 5000=true := by
  exact join (n:=1000) run4000 (by decide +kernel)
private theorem run6000 : block 30000 6000=true := by
  exact join (n:=1000) run5000 (by decide +kernel)
private theorem run7000 : block 30000 7000=true := by
  exact join (n:=1000) run6000 (by decide +kernel)
private theorem run8000 : block 30000 8000=true := by
  exact join (n:=1000) run7000 (by decide +kernel)
private theorem run9000 : block 30000 9000=true := by
  exact join (n:=1000) run8000 (by decide +kernel)
private theorem run10000 : block 30000 10000=true := by
  exact join (n:=1000) run9000 (by decide +kernel)
private theorem run11000 : block 30000 11000=true := by
  exact join (n:=1000) run10000 (by decide +kernel)
private theorem run12000 : block 30000 12000=true := by
  exact join (n:=1000) run11000 (by decide +kernel)
private theorem run13000 : block 30000 13000=true := by
  exact join (n:=1000) run12000 (by decide +kernel)
private theorem run14000 : block 30000 14000=true := by
  exact join (n:=1000) run13000 (by decide +kernel)
private theorem run15000 : block 30000 15000=true := by
  exact join (n:=1000) run14000 (by decide +kernel)
private theorem run16000 : block 30000 16000=true := by
  exact join (n:=1000) run15000 (by decide +kernel)
private theorem run17000 : block 30000 17000=true := by
  exact join (n:=1000) run16000 (by decide +kernel)
private theorem run18000 : block 30000 18000=true := by
  exact join (n:=1000) run17000 (by decide +kernel)
private theorem run19000 : block 30000 19000=true := by
  exact join (n:=1000) run18000 (by decide +kernel)
private theorem run20000 : block 30000 20000=true := by
  exact join (n:=1000) run19000 (by decide +kernel)
private theorem run21000 : block 30000 21000=true := by
  exact join (n:=1000) run20000 (by decide +kernel)
private theorem run22000 : block 30000 22000=true := by
  exact join (n:=1000) run21000 (by decide +kernel)
private theorem run23000 : block 30000 23000=true := by
  exact join (n:=1000) run22000 (by decide +kernel)
private theorem run24000 : block 30000 24000=true := by
  exact join (n:=1000) run23000 (by decide +kernel)
private theorem run25000 : block 30000 25000=true := by
  exact join (n:=1000) run24000 (by decide +kernel)
private theorem run26000 : block 30000 26000=true := by
  exact join (n:=1000) run25000 (by decide +kernel)
private theorem run27000 : block 30000 27000=true := by
  exact join (n:=1000) run26000 (by decide +kernel)
private theorem run28000 : block 30000 28000=true := by
  exact join (n:=1000) run27000 (by decide +kernel)
private theorem run29000 : block 30000 29000=true := by
  exact join (n:=1000) run28000 (by decide +kernel)
private theorem run30000 : block 30000 30000=true := by
  exact join (n:=1000) run29000 (by decide +kernel)
private theorem run31000 : block 30000 31000=true := by
  exact join (n:=1000) run30000 (by decide +kernel)
private theorem run32000 : block 30000 32000=true := by
  exact join (n:=1000) run31000 (by decide +kernel)
private theorem run33000 : block 30000 33000=true := by
  exact join (n:=1000) run32000 (by decide +kernel)
private theorem run34000 : block 30000 34000=true := by
  exact join (n:=1000) run33000 (by decide +kernel)
private theorem run35000 : block 30000 35000=true := by
  exact join (n:=1000) run34000 (by decide +kernel)
private theorem run36000 : block 30000 36000=true := by
  exact join (n:=1000) run35000 (by decide +kernel)
private theorem run37000 : block 30000 37000=true := by
  exact join (n:=1000) run36000 (by decide +kernel)
private theorem run38000 : block 30000 38000=true := by
  exact join (n:=1000) run37000 (by decide +kernel)
private theorem run39000 : block 30000 39000=true := by
  exact join (n:=1000) run38000 (by decide +kernel)
private theorem run40000 : block 30000 40000=true := by
  exact join (n:=1000) run39000 (by decide +kernel)
private theorem run41000 : block 30000 41000=true := by
  exact join (n:=1000) run40000 (by decide +kernel)
private theorem run42000 : block 30000 42000=true := by
  exact join (n:=1000) run41000 (by decide +kernel)
private theorem run43000 : block 30000 43000=true := by
  exact join (n:=1000) run42000 (by decide +kernel)
private theorem run44000 : block 30000 44000=true := by
  exact join (n:=1000) run43000 (by decide +kernel)
private theorem run45000 : block 30000 45000=true := by
  exact join (n:=1000) run44000 (by decide +kernel)
private theorem run46000 : block 30000 46000=true := by
  exact join (n:=1000) run45000 (by decide +kernel)
private theorem run47000 : block 30000 47000=true := by
  exact join (n:=1000) run46000 (by decide +kernel)
private theorem run48000 : block 30000 48000=true := by
  exact join (n:=1000) run47000 (by decide +kernel)
private theorem run49000 : block 30000 49000=true := by
  exact join (n:=1000) run48000 (by decide +kernel)
private theorem run50000 : block 30000 50000=true := by
  exact join (n:=1000) run49000 (by decide +kernel)
private theorem run51000 : block 30000 51000=true := by
  exact join (n:=1000) run50000 (by decide +kernel)
private theorem run52000 : block 30000 52000=true := by
  exact join (n:=1000) run51000 (by decide +kernel)
private theorem run53000 : block 30000 53000=true := by
  exact join (n:=1000) run52000 (by decide +kernel)
private theorem run54000 : block 30000 54000=true := by
  exact join (n:=1000) run53000 (by decide +kernel)
private theorem run55000 : block 30000 55000=true := by
  exact join (n:=1000) run54000 (by decide +kernel)
private theorem run56000 : block 30000 56000=true := by
  exact join (n:=1000) run55000 (by decide +kernel)
private theorem run57000 : block 30000 57000=true := by
  exact join (n:=1000) run56000 (by decide +kernel)
private theorem run58000 : block 30000 58000=true := by
  exact join (n:=1000) run57000 (by decide +kernel)
private theorem run59000 : block 30000 59000=true := by
  exact join (n:=1000) run58000 (by decide +kernel)
private theorem run60000 : block 30000 60000=true := by
  exact join (n:=1000) run59000 (by decide +kernel)
private theorem run61000 : block 30000 61000=true := by
  exact join (n:=1000) run60000 (by decide +kernel)
private theorem run62000 : block 30000 62000=true := by
  exact join (n:=1000) run61000 (by decide +kernel)
private theorem run63000 : block 30000 63000=true := by
  exact join (n:=1000) run62000 (by decide +kernel)
private theorem run64000 : block 30000 64000=true := by
  exact join (n:=1000) run63000 (by decide +kernel)
private theorem run65000 : block 30000 65000=true := by
  exact join (n:=1000) run64000 (by decide +kernel)
private theorem run66000 : block 30000 66000=true := by
  exact join (n:=1000) run65000 (by decide +kernel)
private theorem run67000 : block 30000 67000=true := by
  exact join (n:=1000) run66000 (by decide +kernel)
private theorem run68000 : block 30000 68000=true := by
  exact join (n:=1000) run67000 (by decide +kernel)
private theorem run69000 : block 30000 69000=true := by
  exact join (n:=1000) run68000 (by decide +kernel)
private theorem run70000 : block 30000 70000=true := by
  exact join (n:=1000) run69000 (by decide +kernel)
private theorem run71000 : block 30000 71000=true := by
  exact join (n:=1000) run70000 (by decide +kernel)
private theorem run72000 : block 30000 72000=true := by
  exact join (n:=1000) run71000 (by decide +kernel)
private theorem run73000 : block 30000 73000=true := by
  exact join (n:=1000) run72000 (by decide +kernel)
private theorem run74000 : block 30000 74000=true := by
  exact join (n:=1000) run73000 (by decide +kernel)
private theorem run75000 : block 30000 75000=true := by
  exact join (n:=1000) run74000 (by decide +kernel)
private theorem run76000 : block 30000 76000=true := by
  exact join (n:=1000) run75000 (by decide +kernel)
private theorem run77000 : block 30000 77000=true := by
  exact join (n:=1000) run76000 (by decide +kernel)
private theorem run78000 : block 30000 78000=true := by
  exact join (n:=1000) run77000 (by decide +kernel)
private theorem run79000 : block 30000 79000=true := by
  exact join (n:=1000) run78000 (by decide +kernel)
private theorem run80000 : block 30000 80000=true := by
  exact join (n:=1000) run79000 (by decide +kernel)
private theorem run81000 : block 30000 81000=true := by
  exact join (n:=1000) run80000 (by decide +kernel)
private theorem run82000 : block 30000 82000=true := by
  exact join (n:=1000) run81000 (by decide +kernel)
private theorem run83000 : block 30000 83000=true := by
  exact join (n:=1000) run82000 (by decide +kernel)
private theorem run84000 : block 30000 84000=true := by
  exact join (n:=1000) run83000 (by decide +kernel)
private theorem run85000 : block 30000 85000=true := by
  exact join (n:=1000) run84000 (by decide +kernel)
private theorem run86000 : block 30000 86000=true := by
  exact join (n:=1000) run85000 (by decide +kernel)
private theorem run87000 : block 30000 87000=true := by
  exact join (n:=1000) run86000 (by decide +kernel)
private theorem run88000 : block 30000 88000=true := by
  exact join (n:=1000) run87000 (by decide +kernel)
private theorem run89000 : block 30000 89000=true := by
  exact join (n:=1000) run88000 (by decide +kernel)
private theorem run90000 : block 30000 90000=true := by
  exact join (n:=1000) run89000 (by decide +kernel)
private theorem run91000 : block 30000 91000=true := by
  exact join (n:=1000) run90000 (by decide +kernel)
private theorem run92000 : block 30000 92000=true := by
  exact join (n:=1000) run91000 (by decide +kernel)
private theorem run93000 : block 30000 93000=true := by
  exact join (n:=1000) run92000 (by decide +kernel)
private theorem run94000 : block 30000 94000=true := by
  exact join (n:=1000) run93000 (by decide +kernel)
private theorem run95000 : block 30000 95000=true := by
  exact join (n:=1000) run94000 (by decide +kernel)
private theorem run96000 : block 30000 96000=true := by
  exact join (n:=1000) run95000 (by decide +kernel)
private theorem run97000 : block 30000 97000=true := by
  exact join (n:=1000) run96000 (by decide +kernel)
private theorem run98000 : block 30000 98000=true := by
  exact join (n:=1000) run97000 (by decide +kernel)
private theorem run99000 : block 30000 99000=true := by
  exact join (n:=1000) run98000 (by decide +kernel)
private theorem run100000 : block 30000 100000=true := by
  exact join (n:=1000) run99000 (by decide +kernel)
private theorem run101000 : block 30000 101000=true := by
  exact join (n:=1000) run100000 (by decide +kernel)
private theorem run102000 : block 30000 102000=true := by
  exact join (n:=1000) run101000 (by decide +kernel)
private theorem run103000 : block 30000 103000=true := by
  exact join (n:=1000) run102000 (by decide +kernel)
private theorem run104000 : block 30000 104000=true := by
  exact join (n:=1000) run103000 (by decide +kernel)
private theorem run105000 : block 30000 105000=true := by
  exact join (n:=1000) run104000 (by decide +kernel)
private theorem run106000 : block 30000 106000=true := by
  exact join (n:=1000) run105000 (by decide +kernel)
private theorem run107000 : block 30000 107000=true := by
  exact join (n:=1000) run106000 (by decide +kernel)
private theorem run108000 : block 30000 108000=true := by
  exact join (n:=1000) run107000 (by decide +kernel)
private theorem run109000 : block 30000 109000=true := by
  exact join (n:=1000) run108000 (by decide +kernel)
private theorem run110000 : block 30000 110000=true := by
  exact join (n:=1000) run109000 (by decide +kernel)
private theorem run111000 : block 30000 111000=true := by
  exact join (n:=1000) run110000 (by decide +kernel)
private theorem run112000 : block 30000 112000=true := by
  exact join (n:=1000) run111000 (by decide +kernel)
private theorem run113000 : block 30000 113000=true := by
  exact join (n:=1000) run112000 (by decide +kernel)
private theorem run114000 : block 30000 114000=true := by
  exact join (n:=1000) run113000 (by decide +kernel)
private theorem run115000 : block 30000 115000=true := by
  exact join (n:=1000) run114000 (by decide +kernel)
private theorem run116000 : block 30000 116000=true := by
  exact join (n:=1000) run115000 (by decide +kernel)
private theorem run117000 : block 30000 117000=true := by
  exact join (n:=1000) run116000 (by decide +kernel)
private theorem run118000 : block 30000 118000=true := by
  exact join (n:=1000) run117000 (by decide +kernel)
private theorem run119000 : block 30000 119000=true := by
  exact join (n:=1000) run118000 (by decide +kernel)
private theorem run120000 : block 30000 120000=true := by
  exact join (n:=1000) run119000 (by decide +kernel)

theorem long_floor {d p : ℕ} (hd : 26≤d) (hs : d≤150000)
    (hp : p.Prime) (hl : d<p) (hg : 1<a d-a (d-1)) :
    a d < mult d p*(a d-a (d-1)) := by
  by_cases h : d≤30000
  · exact finite_floor hd h hp hl hg
  have h := block_ok run120000 (d:=d) (by omega) (by omega)
  unfold pass at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    table_eq d (by omega) (by omega),table_eq (d-1) (by omega) (by omega)] at h
  obtain h|⟨⟨⟨hi,hi'⟩,hr⟩,ht⟩ := h
  · omega
  have h₀ := LongLucas.row_prime hr
  rw [table_eq (marker d) (by omega) (by omega)] at h₀ ht
  have h₁ := preceding_floor hi (by omega) hp (by omega) hi' h₀
    (show a (marker d)^1∣a (marker d) by simp)
  rw [pow_one] at h₁
  exact ht.trans_le (Nat.mul_le_mul_right _ (by omega))

theorem long_unaligned {d p h C : ℕ} (hu : Bad (d*p)) (hd : 26≤d)
    (hs : d≤150000) (hc : ¬d.Prime) (hp : p.Prime) (hl : d<p)
    (hy : h∣a (d-1)) (hz : h∣a (p-1)) (hn : h∣a (d*p-1))
    (hc' : 0<C) (hv : a d∣C*mult d p)
    (hw : C*mult d p*(a d-a (d-1))<a d*(C+h)) :
    Bad d ∧ Earlier (d*p) := by
  have h₀ := (offset_split hu (by omega) (by omega) hp hy hz hn hc' hv).resolve_right hw.not_ge
  have h₁ := increasing (by omega : d-1<d)
  have h₂ : a d=a (d-1)+1 := by
    by_contra! h
    exact h₀.not_gt (long_floor hd hs hp hl (by omega))
  have h₃ : Bad d := ⟨by omega,hc,by omega,by omega,h₂⟩
  have h₄ : d<d*p := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (by omega : 0<d)
  exact ⟨h₃,d,h₄,h₃⟩

end A211384Global
#print axioms A211384Global.long_floor
#print axioms A211384Global.long_unaligned
