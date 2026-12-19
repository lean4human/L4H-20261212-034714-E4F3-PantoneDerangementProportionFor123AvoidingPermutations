import Target
import Modules.SecondMomentFinal

open Filter
open scoped Topology

theorem wishpool_solution : wishpool_target_prop := by
  have ht : Tendsto (fun n => ((Pantone.derangingAvoiders n).card : ℝ) / ((Pantone.avoiders n).card : ℝ))
    atTop (nhds (9/16 : ℝ)) := by
    simp_rw [Pantone.ratio_decomposition]
    convert (tendsto_const_nhds.sub Pantone.mean_limit).add Pantone.two_fixed_limit using 1
    norm_num
  unfold wishpool_target_prop
  dsimp only
  unfold Pantone.derangingAvoiders Pantone.avoiders Pantone.avoids123 Pantone.derangement at ht
  convert ht using 1
  funext n
  congr 1 <;> congr 1 <;> congr 1 <;> ext p <;> simp
