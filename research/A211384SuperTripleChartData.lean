import A211384SuperTripleChartCheck

/-!
# Eleven certificates for exceptional prime pairs
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Chart

def sheet : ℕ → ℕ → Sheet
  | 2,3 => ⟨2,[⟨2,5,1⟩,⟨3,3,1⟩]⟩
  | 3,5 => ⟨9,[⟨3,3,1⟩,⟨5,5,1⟩]⟩
  | 5,7 => ⟨26,[⟨5,5,1⟩,⟨7,7,1⟩]⟩
  | 2,11 => ⟨10,[⟨2,3,1⟩,⟨2,5,1⟩,⟨2,7,3⟩,⟨3,3,4⟩]⟩
  | 11,13 => ⟨11,[⟨2,3,1⟩,⟨2,5,1⟩,⟨2,5,3⟩,⟨2,5,5⟩,⟨2,7,2⟩,
      ⟨3,3,10⟩,⟨3,3,30⟩,⟨3,7,4⟩,⟨5,5,2⟩,⟨5,5,10⟩]⟩
  | 11,17 => ⟨17,[⟨2,3,2⟩,⟨2,3,4⟩,⟨2,3,6⟩,⟨2,5,1⟩,⟨2,5,5⟩,
      ⟨2,5,7⟩,⟨2,7,25⟩,⟨3,5,8⟩,⟨3,5,24⟩,⟨5,7,1⟩,
      ⟨5,7,5⟩]⟩
  | 11,19 => ⟨197,[⟨2,3,21⟩,⟨2,3,63⟩,⟨2,7,1⟩,⟨2,7,2⟩,⟨2,7,7⟩,
      ⟨2,7,14⟩,⟨3,3,4⟩,⟨3,3,7⟩,⟨3,3,7⟩,⟨3,3,21⟩,
      ⟨7,7,1⟩]⟩
  | 11,37 => ⟨11,[⟨2,3,19⟩,⟨2,3,20⟩,⟨2,5,3⟩,⟨2,5,5⟩,⟨2,5,6⟩,
      ⟨2,5,10⟩,⟨2,7,57⟩,⟨3,5,1⟩,⟨3,5,5⟩,⟨3,5,7⟩,
      ⟨3,5,25⟩,⟨5,7,1⟩,⟨7,7,15⟩]⟩
  | 11,113 => ⟨12,[⟨2,5,49⟩,⟨2,5,245⟩,⟨2,7,6⟩,⟨3,3,38⟩,⟨5,7,1⟩,
      ⟨5,7,1⟩,⟨5,7,5⟩,⟨5,7,35⟩,⟨7,7,5⟩,⟨7,7,7⟩,
      ⟨7,7,49⟩]⟩
  | 11,257 => ⟨37,[⟨2,5,1⟩,⟨2,5,2⟩,⟨3,3,4⟩,⟨3,3,625⟩,⟨3,5,1⟩,
      ⟨3,5,5⟩,⟨3,5,15⟩,⟨3,5,25⟩,⟨3,5,125⟩,⟨3,7,35⟩,
      ⟨3,7,245⟩,⟨5,7,3⟩,⟨7,7,5⟩,⟨7,7,35⟩,⟨7,7,37⟩]⟩
  | 19,37 => ⟨686,[⟨2,7,7⟩,⟨2,7,49⟩,⟨3,3,49⟩,⟨3,5,13⟩,⟨3,7,1⟩,
      ⟨3,7,7⟩,⟨3,7,65⟩,⟨7,7,1⟩,⟨7,7,3⟩,⟨7,7,7⟩]⟩
  | _,_ => ⟨0,[]⟩

theorem check (h : Listed p q) : valid p q (sheet p q) := by
  simp only [Listed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    unfold valid good <;> decide +kernel

end Chart
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Chart.check
