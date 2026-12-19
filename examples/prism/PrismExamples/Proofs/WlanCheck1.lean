import PrismExamples.Proofs.WlanTable

/-! # wlan: the kernel's check of the abstract states, part 1 of 4

For `Proofs/Wlan.lean`: the table's rows 0 to 4 (`rows0` .. `rows4`), in slices of 100,
each its own kernel check (`decide +kernel`). The check is split over 4 files so that no one Lean process
holds the kernel's work for all of them. -/

namespace PrismExamples.Proofs.Wlan
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact.Mdp PrismExamples.Wlan

theorem slice0_0 : ((rows0.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice0_1 : ((rows0.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice0_2 : ((rows0.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice0_3 : ((rows0.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk0 : rows0.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice0_0 (all_drop_step 100 100 slice0_1
    (all_drop_step 200 100 slice0_2 (all_drop_step 300 100 slice0_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice1_0 : ((rows1.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice1_1 : ((rows1.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice1_2 : ((rows1.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice1_3 : ((rows1.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk1 : rows1.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice1_0 (all_drop_step 100 100 slice1_1
    (all_drop_step 200 100 slice1_2 (all_drop_step 300 100 slice1_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice2_0 : ((rows2.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice2_1 : ((rows2.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice2_2 : ((rows2.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice2_3 : ((rows2.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk2 : rows2.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice2_0 (all_drop_step 100 100 slice2_1
    (all_drop_step 200 100 slice2_2 (all_drop_step 300 100 slice2_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice3_0 : ((rows3.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice3_1 : ((rows3.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice3_2 : ((rows3.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice3_3 : ((rows3.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk3 : rows3.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice3_0 (all_drop_step 100 100 slice3_1
    (all_drop_step 200 100 slice3_2 (all_drop_step 300 100 slice3_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice4_0 : ((rows4.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice4_1 : ((rows4.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice4_2 : ((rows4.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice4_3 : ((rows4.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk4 : rows4.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice4_0 (all_drop_step 100 100 slice4_1
    (all_drop_step 200 100 slice4_2 (all_drop_step 300 100 slice4_3 (all_drop_end 400 (by decide +kernel))))))

end PrismExamples.Proofs.Wlan
