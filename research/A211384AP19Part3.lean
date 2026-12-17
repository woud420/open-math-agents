import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 22500 through 29999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_750 : window 750 5 := by decide +kernel
private theorem sub_755 : window 755 5 := by decide +kernel
private theorem sub_760 : window 760 5 := by decide +kernel
private theorem sub_765 : window 765 5 := by decide +kernel
private theorem sub_770 : window 770 5 := by decide +kernel
private theorem sub_775 : window 775 5 := by decide +kernel
private theorem sub_780 : window 780 5 := by decide +kernel
private theorem sub_785 : window 785 5 := by decide +kernel
private theorem sub_790 : window 790 5 := by decide +kernel
private theorem sub_795 : window 795 5 := by decide +kernel
private theorem sub_800 : window 800 5 := by decide +kernel
private theorem sub_805 : window 805 5 := by decide +kernel
private theorem sub_810 : window 810 5 := by decide +kernel
private theorem sub_815 : window 815 5 := by decide +kernel
private theorem sub_820 : window 820 5 := by decide +kernel
private theorem sub_825 : window 825 5 := by decide +kernel
private theorem sub_830 : window 830 5 := by decide +kernel
private theorem sub_835 : window 835 5 := by decide +kernel
private theorem sub_840 : window 840 5 := by decide +kernel
private theorem sub_845 : window 845 5 := by decide +kernel
private theorem sub_850 : window 850 5 := by decide +kernel
private theorem sub_855 : window 855 5 := by decide +kernel
private theorem sub_860 : window 860 5 := by decide +kernel
private theorem sub_865 : window 865 5 := by decide +kernel
private theorem sub_870 : window 870 5 := by decide +kernel
private theorem sub_875 : window 875 5 := by decide +kernel
private theorem sub_880 : window 880 5 := by decide +kernel
private theorem sub_885 : window 885 5 := by decide +kernel
private theorem sub_890 : window 890 5 := by decide +kernel
private theorem sub_895 : window 895 5 := by decide +kernel
private theorem sub_900 : window 900 5 := by decide +kernel
private theorem sub_905 : window 905 5 := by decide +kernel
private theorem sub_910 : window 910 5 := by decide +kernel
private theorem sub_915 : window 915 5 := by decide +kernel
private theorem sub_920 : window 920 5 := by decide +kernel
private theorem sub_925 : window 925 5 := by decide +kernel
private theorem sub_930 : window 930 5 := by decide +kernel
private theorem sub_935 : window 935 5 := by decide +kernel
private theorem sub_940 : window 940 5 := by decide +kernel
private theorem sub_945 : window 945 5 := by decide +kernel
private theorem sub_950 : window 950 5 := by decide +kernel
private theorem sub_955 : window 955 5 := by decide +kernel
private theorem sub_960 : window 960 5 := by decide +kernel
private theorem sub_965 : window 965 5 := by decide +kernel
private theorem sub_970 : window 970 5 := by decide +kernel
private theorem sub_975 : window 975 5 := by decide +kernel
private theorem sub_980 : window 980 5 := by decide +kernel
private theorem sub_985 : window 985 5 := by decide +kernel
private theorem sub_990 : window 990 5 := by decide +kernel
private theorem sub_995 : window 995 5 := by decide +kernel

theorem sweep_3 : window 750 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_750 (window.add sub_755 sub_760))
    (window.add sub_765 (window.add sub_770 sub_775)))
    (window.add (window.add sub_780 (window.add sub_785 sub_790))
    (window.add sub_795 (window.add sub_800 sub_805))))
    (window.add (window.add (window.add sub_810 (window.add sub_815 sub_820))
    (window.add sub_825 (window.add sub_830 sub_835)))
    (window.add (window.add sub_840 (window.add sub_845 sub_850))
    (window.add (window.add sub_855 sub_860)
    (window.add sub_865 sub_870)))))
    (window.add (window.add (window.add (window.add sub_875 (window.add sub_880 sub_885))
    (window.add sub_890 (window.add sub_895 sub_900)))
    (window.add (window.add sub_905 (window.add sub_910 sub_915))
    (window.add sub_920 (window.add sub_925 sub_930))))
    (window.add (window.add (window.add sub_935 (window.add sub_940 sub_945))
    (window.add sub_950 (window.add sub_955 sub_960)))
    (window.add (window.add sub_965 (window.add sub_970 sub_975))
    (window.add (window.add sub_980 sub_985)
    (window.add sub_990 sub_995))))))

end A211384AP19
#print axioms A211384AP19.sweep_3
