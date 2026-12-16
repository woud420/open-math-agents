import A211384MidAPData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.MidAP
set_option maxHeartbeats 70000000
set_option maxRecDepth 25000

theorem sample_800 : ∀ n : Fin 100,
    passes (9*(800+n.val)) && passes (10*(800+n.val)) := by decide +kernel

theorem sample_900 : ∀ n : Fin 100,
    passes (9*(900+n.val)) && passes (10*(900+n.val)) := by decide +kernel

theorem sample_1000 : ∀ n : Fin 100,
    passes (9*(1000+n.val)) && passes (10*(1000+n.val)) := by decide +kernel

theorem sample_1100 : ∀ n : Fin 100,
    passes (9*(1100+n.val)) && passes (10*(1100+n.val)) := by decide +kernel

theorem sample_1200 : ∀ n : Fin 100,
    passes (9*(1200+n.val)) && passes (10*(1200+n.val)) := by decide +kernel

theorem sample_1300 : ∀ n : Fin 100,
    passes (9*(1300+n.val)) && passes (10*(1300+n.val)) := by decide +kernel

theorem sample_1400 : ∀ n : Fin 100,
    passes (9*(1400+n.val)) && passes (10*(1400+n.val)) := by decide +kernel

theorem sample_1500 : ∀ n : Fin 100,
    passes (9*(1500+n.val)) && passes (10*(1500+n.val)) := by decide +kernel

end A211384AP.MidAP
