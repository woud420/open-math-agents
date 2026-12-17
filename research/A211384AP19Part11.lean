import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 82500 through 89999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_2750 : window 2750 5 := by decide +kernel
private theorem sub_2755 : window 2755 5 := by decide +kernel
private theorem sub_2760 : window 2760 5 := by decide +kernel
private theorem sub_2765 : window 2765 5 := by decide +kernel
private theorem sub_2770 : window 2770 5 := by decide +kernel
private theorem sub_2775 : window 2775 5 := by decide +kernel
private theorem sub_2780 : window 2780 5 := by decide +kernel
private theorem sub_2785 : window 2785 5 := by decide +kernel
private theorem sub_2790 : window 2790 5 := by decide +kernel
private theorem sub_2795 : window 2795 5 := by decide +kernel
private theorem sub_2800 : window 2800 5 := by decide +kernel
private theorem sub_2805 : window 2805 5 := by decide +kernel
private theorem sub_2810 : window 2810 5 := by decide +kernel
private theorem sub_2815 : window 2815 5 := by decide +kernel
private theorem sub_2820 : window 2820 5 := by decide +kernel
private theorem sub_2825 : window 2825 5 := by decide +kernel
private theorem sub_2830 : window 2830 5 := by decide +kernel
private theorem sub_2835 : window 2835 5 := by decide +kernel
private theorem sub_2840 : window 2840 5 := by decide +kernel
private theorem sub_2845 : window 2845 5 := by decide +kernel
private theorem sub_2850 : window 2850 5 := by decide +kernel
private theorem sub_2855 : window 2855 5 := by decide +kernel
private theorem sub_2860 : window 2860 5 := by decide +kernel
private theorem sub_2865 : window 2865 5 := by decide +kernel
private theorem sub_2870 : window 2870 5 := by decide +kernel
private theorem sub_2875 : window 2875 5 := by decide +kernel
private theorem sub_2880 : window 2880 5 := by decide +kernel
private theorem sub_2885 : window 2885 5 := by decide +kernel
private theorem sub_2890 : window 2890 5 := by decide +kernel
private theorem sub_2895 : window 2895 5 := by decide +kernel
private theorem sub_2900 : window 2900 5 := by decide +kernel
private theorem sub_2905 : window 2905 5 := by decide +kernel
private theorem sub_2910 : window 2910 5 := by decide +kernel
private theorem sub_2915 : window 2915 5 := by decide +kernel
private theorem sub_2920 : window 2920 5 := by decide +kernel
private theorem sub_2925 : window 2925 5 := by decide +kernel
private theorem sub_2930 : window 2930 5 := by decide +kernel
private theorem sub_2935 : window 2935 5 := by decide +kernel
private theorem sub_2940 : window 2940 5 := by decide +kernel
private theorem sub_2945 : window 2945 5 := by decide +kernel
private theorem sub_2950 : window 2950 5 := by decide +kernel
private theorem sub_2955 : window 2955 5 := by decide +kernel
private theorem sub_2960 : window 2960 5 := by decide +kernel
private theorem sub_2965 : window 2965 5 := by decide +kernel
private theorem sub_2970 : window 2970 5 := by decide +kernel
private theorem sub_2975 : window 2975 5 := by decide +kernel
private theorem sub_2980 : window 2980 5 := by decide +kernel
private theorem sub_2985 : window 2985 5 := by decide +kernel
private theorem sub_2990 : window 2990 5 := by decide +kernel
private theorem sub_2995 : window 2995 5 := by decide +kernel

theorem sweep_11 : window 2750 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_2750 (window.add sub_2755 sub_2760))
    (window.add sub_2765 (window.add sub_2770 sub_2775)))
    (window.add (window.add sub_2780 (window.add sub_2785 sub_2790))
    (window.add sub_2795 (window.add sub_2800 sub_2805))))
    (window.add (window.add (window.add sub_2810 (window.add sub_2815 sub_2820))
    (window.add sub_2825 (window.add sub_2830 sub_2835)))
    (window.add (window.add sub_2840 (window.add sub_2845 sub_2850))
    (window.add (window.add sub_2855 sub_2860)
    (window.add sub_2865 sub_2870)))))
    (window.add (window.add (window.add (window.add sub_2875 (window.add sub_2880 sub_2885))
    (window.add sub_2890 (window.add sub_2895 sub_2900)))
    (window.add (window.add sub_2905 (window.add sub_2910 sub_2915))
    (window.add sub_2920 (window.add sub_2925 sub_2930))))
    (window.add (window.add (window.add sub_2935 (window.add sub_2940 sub_2945))
    (window.add sub_2950 (window.add sub_2955 sub_2960)))
    (window.add (window.add sub_2965 (window.add sub_2970 sub_2975))
    (window.add (window.add sub_2980 sub_2985)
    (window.add sub_2990 sub_2995))))))

end A211384AP19
#print axioms A211384AP19.sweep_11
