import A211384MidAPData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.MidAP
set_option maxHeartbeats 70000000
set_option maxRecDepth 25000

theorem sample_0 : ∀ n : Fin 100,
    passes (9*(0+n.val)) && passes (10*(0+n.val)) := by decide +kernel

theorem sample_100 : ∀ n : Fin 100,
    passes (9*(100+n.val)) && passes (10*(100+n.val)) := by decide +kernel

theorem sample_200 : ∀ n : Fin 100,
    passes (9*(200+n.val)) && passes (10*(200+n.val)) := by decide +kernel

theorem sample_300 : ∀ n : Fin 100,
    passes (9*(300+n.val)) && passes (10*(300+n.val)) := by decide +kernel

theorem sample_400 : ∀ n : Fin 100,
    passes (9*(400+n.val)) && passes (10*(400+n.val)) := by decide +kernel

theorem sample_500 : ∀ n : Fin 100,
    passes (9*(500+n.val)) && passes (10*(500+n.val)) := by decide +kernel

theorem sample_600 : ∀ n : Fin 100,
    passes (9*(600+n.val)) && passes (10*(600+n.val)) := by decide +kernel

theorem sample_700 : ∀ n : Fin 100,
    passes (9*(700+n.val)) && passes (10*(700+n.val)) := by decide +kernel

end A211384AP.MidAP
