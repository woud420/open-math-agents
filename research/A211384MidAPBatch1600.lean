import A211384MidAPData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.MidAP
set_option maxHeartbeats 70000000
set_option maxRecDepth 25000

theorem sample_1600 : ∀ n : Fin 100,
    passes (9*(1600+n.val)) && passes (10*(1600+n.val)) := by decide +kernel

theorem sample_1700 : ∀ n : Fin 100,
    passes (9*(1700+n.val)) && passes (10*(1700+n.val)) := by decide +kernel

theorem sample_1800 : ∀ n : Fin 100,
    passes (9*(1800+n.val)) && passes (10*(1800+n.val)) := by decide +kernel

theorem sample_1900 : ∀ n : Fin 100,
    passes (9*(1900+n.val)) && passes (10*(1900+n.val)) := by decide +kernel

theorem sample_2000 : ∀ n : Fin 100,
    passes (9*(2000+n.val)) && passes (10*(2000+n.val)) := by decide +kernel

theorem sample_2100 : ∀ n : Fin 100,
    passes (9*(2100+n.val)) && passes (10*(2100+n.val)) := by decide +kernel

theorem sample_2200 : ∀ n : Fin 100,
    passes (9*(2200+n.val)) && passes (10*(2200+n.val)) := by decide +kernel

theorem sample_2300 : ∀ n : Fin 100,
    passes (9*(2300+n.val)) && passes (10*(2300+n.val)) := by decide +kernel

end A211384AP.MidAP
