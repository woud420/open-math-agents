import A211384UniversalTree

/-!
# Checked obstructions to a jump at a smooth half index
-/
namespace A211384Universal
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384GreedyTable.Fifth A211384Edge A211384Global.Lucas
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000

private def cert : List Witness :=
  [(286199923,3,29,[(2,1),(3,1),(61,1),(781967,1)]),
    (7947587,5,23,[(2,1),(19,1),(209147,1)]),
    (11745901,2,24,[(2,2),(3,2),(5,2),(31,1),(421,1)]),
    (493327843,3,29,[(2,1),(3,1),(7,1),(11745901,1)]),
    (10582751,7,24,[(2,1),(5,3),(42331,1)]),
    (639271267,2,30,[(2,1),(3,1),(53,1),(109,1),(18443,1)]),
    (888623731,7,30,[(2,1),(3,3),(5,1),(19,1),(83,1),(2087,1)]),
    (25237913,3,25,[(2,3),(7,1),(450677,1)]),
    (63832680907,2,36,[(2,1),(3,1),(96461,1),(110291,1)]),
    (11854082287,3,34,[(2,1),(3,2),(17,1),(23,1),(1684297,1)]),
    (71124493723,2,37,[(2,1),(3,1),(11854082287,1)]),
    (40456951,12,26,[(2,1),(3,1),(5,2),(269713,1)]),
    (5583059239,3,33,[(2,1),(3,1),(23,1),(40456951,1)]),
    (167491777171,3,38,[(2,1),(3,1),(5,1),(5583059239,1)]),
    (3816773407,3,32,[(2,1),(3,3),(37,1),(1910297,1)]),
    (24497237,2,25,[(2,2),(53,1),(115553,1)]),
    (351045406211,6,39,[(2,1),(5,1),(1433,1),(24497237,1)]),
    (2106272437267,2,41,[(2,1),(3,1),(351045406211,1)]),
    (17409019444603,2,44,[(2,1),(3,1),(1506563,1),(1925909,1)]),
    (129750631,21,27,[(2,1),(3,1),(5,1),(17,1),(254413,1)]),
    (24652619891,6,35,[(2,1),(5,1),(19,1),(129750631,1)]),
    (5140271,11,23,[(2,1),(5,1),(23,1),(22349,1)]),
    (68715142729,17,36,[(2,3),(3,1),(557,1),(5140271,1)]),
    (4717844269487683,2,53,[(2,1),(3,1),(11443,1),(68715142729,1)]),
    (719050723,2,30,[(2,1),(3,1),(13,2),(709123,1)]),
    (20294837064603379,2,55,[(2,1),(3,2),(1187,1),(1321,1),(719050723,1)]),
    (11809777242253,15,44,[(2,2),(3,1),(11,2),(17,1),(41,1),(149,1),(78317,1)]),
    (70858663453519,3,47,[(2,1),(3,1),(11809777242253,1)]),
    (5717339,2,23,[(2,1),(11,1),(17,1),(15287,1)]),
    (11434679,7,24,[(2,1),(5717339,1)]),
    (253445761884320827,3,58,[(2,1),(3,1),(22171,1),(166619,1),(11434679,1)]),
    (13815619,3,24,[(2,1),(3,1),(1097,1),(2099,1)]),
    (240988333,2,28,[(2,2),(3,1),(13,1),(59,1),(26183,1)]),
    (1048022815070272570807,3,70,[(2,1),(3,1),(23,1),(2281,1),(13815619,1),(240988333,1)]),
    (6288136890421635424843,2,73,[(2,1),(3,1),(1048022815070272570807,1)]),
    (5964373,2,23,[(2,2),(3,2),(29,2),(197,1)]),
    (2414020328021,2,42,[(2,2),(5,1),(7,3),(59,1),(5964373,1)]),
    (73145364177536915537227,3,76,[(2,1),(3,1),(5867,1),(860753,1),(2414020328021,1)]),
    (443312327191,12,39,[(2,1),(3,1),(5,1),(211,1),(2281,1),(30703,1)]),
    (4170918055005306514477,6,72,[(2,2),(3,2),(7,1),(109,1),(342527,1),(443312327191,1)])]

private def simple : List (ℕ × ℕ) :=
  [(173,107687),(103,733237),
    (1,286199923),(41,7947587),
    (1,493327843),(53,10582751),
    (1,639271267),(1,888623731),
    (2531,1332281),(1307,25237913),
    (1,63832680907),(1,71124493723),
    (1,167491777171),(61,3816773407),
    (1,2106272437267),(1,17409019444603),
    (4817,24652619891),(1,4717844269487683),
    (1,20294837064603379),(829,70858663453519),
    (1,253445761884320827),(1,6288136890421635424843),
    (1,73145364177536915537227),(31,4170918055005306514477)]

private def conflicts : List (ℕ × ℕ) :=
  [(1,11),(1,3),(167,17),(167,5),(94021,61),(167,14303),
    (431,13),(577,17),(317,5),(563,7),(1,107),(167,84379),
    (631,5),(1,128671),(761,47),(1,217),(1,45931),(271,13),
    (271,5),(431,35),(53,5),(167,241),(401,211),(433957,67),
    (167,13),(1,301),(761,137),(1,66857),(431,5851),(1,9289),
    (137741,7),(100489,4709),(100489,61),(317,127),(103,97),(271,469529),
    (1,71),(167,229),(1,49),(317,161),(100489,173),(1,83),
    (431,47),(8851,163),(167,157),(1,587),(103,233),(523,19),
    (305579,4241),(1,383),(100489,103),(317,157),(431,17)]

private def nines : List ℕ :=
  [87,13,21,339,135,95,37,229,
    535219,11,115,369,201,12729,85,83,
    367,73,98337]

private theorem cert_ok : verify [] cert=true := by decide +kernel

private theorem simple_ok : (simple.all fun (p,q) =>
    available (cert.map Prod.fst) q &&
    (p==1 || (available (cert.map Prod.fst) p && decide (p≤q ∧ p<6269))))=true := by
  decide +kernel

private theorem conflicts_ok : (conflicts.all fun (d,p) =>
    decide (0<d ∧ d≤625000 ∧ 0<p ∧ p≤2500000) &&
    (table5 (4*d)).gcd (table5 p) != 1)=true := by decide +kernel

private theorem nines_ok : (nines.all fun d =>
    decide (0<d ∧ d≤1250000) && table5 (2*d)%9 == 0)=true := by decide +kernel

def accept (b : Bool) (m : ℕ) :=
  decide (m≤1250000) ||
  (conflicts.any fun (d,p) => m%d == 0 && (4*m-1)%p == 0) ||
  (b && nines.any fun d => (2*m-1)%d == 0) ||
  (simple.any fun (p,q) => 4*m-1 == p*q)

def exclude (b : Bool) (m : ℕ) :=
  decide ((if b then 2^80 else 2^32) ≤ m) &&
  [167,317,431].any (fun p : ℕ => m%(p^(if b then 4 else 3 : ℕ)) == 0)

theorem cube_ok : tree (exclude false) (accept false) 8 1 support=true := by
  decide +kernel

theorem high_ok : tree (exclude true) (accept true) 14 1 support=true := by
  decide +kernel

private theorem prime_ok {p : ℕ} (h : available (cert.map Prod.fst) p=true) : p.Prime := by
  unfold available at h
  split at h
  next hl => exact (A211384GreedyTable.prime_iff hl).mp h
  exact verify_sound (by simp [Certified]) cert_ok p (of_decide_eq_true h)

private theorem simple_prev {m p q : ℕ} (h : (p,q)∈simple) (he : 4*m-1=p*q) :
    SimplePrev (4*m) := by
  have hh := List.all_eq_true.mp simple_ok _ h
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
  rcases hh with ⟨hq,rfl | ⟨hp,hl,hb⟩⟩
  · exact .inl ⟨q,1,prime_ok hq,by simpa using he⟩
  exact .inr ⟨p,q,prime_ok hp,prime_ok hq,he,hl,.inl hb⟩

private theorem no_conflict {m d p : ℕ} (hu : Bad (4*m)) (h : (d,p)∈conflicts)
    (hd : d∣m) (hp : p∣4*m-1) : False := by
  have hh := List.all_eq_true.mp conflicts_ok _ h
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hh
  have h₁ := hh.1
  have h₂ := hh.2
  rw [table_eq _ (by omega) (by omega),table_eq _ (by omega) (by omega)] at h₂
  have h₃ : (a (4*m)).Coprime (a (4*m-1)) := by rw [hu.2.2.2.2];simp
  exact h₂ ((h₃.of_dvd_left (term_dvd (Nat.mul_dvd_mul_left 4 hd))).of_dvd_right
    (term_dvd hp)).gcd_eq_one

private theorem no_nine {m d : ℕ} (hw : mult 2 (2*m-1)=3) (ha : ¬3∣a (2*m-1))
    (h : d∈nines) (hd : d∣2*m-1) : False := by
  have hh := List.all_eq_true.mp nines_ok _ h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
  have h₁ := hh.1
  have h₂ := hh.2
  rw [table_eq _ (by omega) (by omega)] at h₂
  have h₃ := (Nat.dvd_of_mod_eq_zero h₂).trans (term_dvd (Nat.mul_dvd_mul_left 2 hd))
  rw [mult_eq 2 (2*m-1),hw] at h₃
  omega

theorem checked_prev {m : ℕ} {b : Bool} (hu : Bad (4*m)) (hl : 1250000 < m)
    (hh : b=true → mult 2 (2*m-1)=3 ∧ ¬3∣a (2*m-1))
    (h : accept b m=true) : SimplePrev (4*m) := by
  simp only [accept,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,List.any_eq_true,
    beq_iff_eq] at h
  rcases h with ((h | ⟨⟨d,p⟩,hc,h₁,h₂⟩) | ⟨hb,d,hc,h₁⟩) | ⟨⟨p,q⟩,hc,h₁⟩
  · omega
  · exact (no_conflict hu hc (Nat.dvd_of_mod_eq_zero h₁) (Nat.dvd_of_mod_eq_zero h₂)).elim
  · exact (no_nine (hh hb).1 (hh hb).2 hc (Nat.dvd_of_mod_eq_zero h₁)).elim
  exact simple_prev hc h₁

end A211384Universal
#print axioms A211384Universal.cube_ok
#print axioms A211384Universal.high_ok
#print axioms A211384Universal.checked_prev
