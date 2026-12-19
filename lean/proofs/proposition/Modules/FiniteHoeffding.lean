import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Classical

namespace Pantone

noncomputable def uniformFinite (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  Measure.uniformOfFinset Finset.univ

theorem uniformFinite_real (α : Type*) [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) :
    (uniformFinite α).real s = ((Finset.univ.filter (·∈s)).card:ℝ)/Fintype.card α := by
  classical
  rw [MeasureTheory.measureReal_def,uniformFinite,Measure.uniformOfFinset_apply,
    ENNReal.toReal_div]
  simp

noncomputable instance uniformFinite_prob (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (uniformFinite α) := by
  constructor
  rw [uniformFinite,Measure.uniformOfFinset_apply]
  simp only [Finset.filter_true,Set.mem_univ,Finset.card_univ]
  exact ENNReal.div_self (by exact_mod_cast Fintype.card_ne_zero) (by simp)

theorem uniformFinite_pi (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (r : ℕ) :
    Measure.pi (fun _ : Fin r => uniformFinite α) = uniformFinite (Fin r → α) := by
  classical
  apply Measure.ext_of_singleton
  intro f
  rw [Measure.pi_singleton]
  simp [uniformFinite,Measure.uniformOfFinset_apply_singleton,ENNReal.inv_pow]

noncomputable def centeredIndicator {α : Type*} (s : Set α) (p : ℝ) (a : α) : ℝ :=
  (if a∈s then 1 else 0)-p

theorem centeredIndicator_mean {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) :
    ∫ a, centeredIndicator s ((uniformFinite α).real s) a ∂uniformFinite α = 0 := by
  classical
  have hs : MeasurableSet s := Set.to_countable s |>.measurableSet
  have he : centeredIndicator s ((uniformFinite α).real s) =
      fun a => s.indicator (1:α→ℝ) a-(uniformFinite α).real s := by
    ext a
    by_cases h : a∈s <;> simp [centeredIndicator,h]
  rw [he]
  have hI : Integrable (s.indicator (1:α→ℝ)) (uniformFinite α) :=
    (integrable_const (1:ℝ)).indicator hs
  rw [integral_sub hI (integrable_const _),integral_indicator_one hs,integral_const]
  simp

theorem finite_hoeffding {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) (r : ℕ) (ε : ℝ) (hε : 0≤ε) :
    let p := ((Finset.univ.filter (·∈s)).card:ℝ)/Fintype.card α
    let C := fun ω : Fin r → α => ((Finset.univ.filter (fun i => ω i∈s)).card:ℝ)
    ((Finset.univ.filter (fun ω : Fin r → α => ε≤|C ω-r*p|)).card:ℝ) /
      Fintype.card (Fin r → α) ≤ 2*Real.exp (-2*ε^2/r) := by
  classical
  dsimp
  let μ := Measure.pi (fun _ : Fin r => uniformFinite α)
  let p := (uniformFinite α).real s
  let X := fun (i : Fin r) (ω : Fin r → α) => centeredIndicator s p (ω i)
  have hpi : μ=uniformFinite (Fin r → α) := uniformFinite_pi α r
  have hind : iIndepFun X μ := by
    apply iIndepFun_pi
    intro i
    exact (measurable_of_finite _).aemeasurable
  have hmean (i : Fin r) : ∫ ω, X i ω ∂μ=0 := by
    rw [show X i=(fun ω : Fin r → α => centeredIndicator s p (ω i)) by rfl,
      integral_comp_eval (μ:=fun _ : Fin r => uniformFinite α)
        ((measurable_of_finite _).aestronglyMeasurable)]
    exact centeredIndicator_mean s
  have hsub (i : Fin r) : HasSubgaussianMGF (X i) (1/4) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ:=μ)
      (a:= -p) (b:=1-p) (X:=X i)
      (measurable_of_finite _).aemeasurable
      (ae_of_all _ (fun ω => by
        change centeredIndicator s p (ω i)∈Set.Icc (-p) (1-p)
        by_cases h : ω i∈s <;> simp [centeredIndicator,h]))
      (hmean i)
    convert h using 1
    norm_num
  have hupper := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
    (s:=Finset.univ) (c:=fun _ => 1/4) (fun i _ => hsub i) hε
  have hindneg : iIndepFun (fun i ω => -X i ω) μ := by
    exact hind.comp (fun _ x => -x) (fun _ => measurable_neg)
  have hsubneg (i : Fin r) : HasSubgaussianMGF (fun ω => -X i ω) (1/4) μ :=
    (hsub i).neg
  have hlower := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindneg
    (s:=Finset.univ) (c:=fun _ => 1/4) (fun i _ => hsubneg i) hε
  simp at hupper hlower
  have hR (ω : Fin r → α) : ∑ i : Fin r, X i ω =
      ((Finset.univ.filter (fun i => ω i∈s)).card:ℝ)-(r:ℝ)*p := by
    change (∑ i : Fin r, ((if ω i∈s then (1:ℝ) else 0)-p)) = _
    rw [Finset.sum_sub_distrib,←Finset.sum_filter]
    simp
  have hS : {ω | ε≤|∑ i : Fin r,X i ω|} ⊆
      {ω | ε≤∑ i : Fin r,X i ω} ∪ {ω | ε≤∑ i : Fin r,-X i ω} := by
    intro ω h
    rw [Set.mem_ofPred_eq,le_abs] at h
    rcases h with h|h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
  have hsum := (measureReal_mono (μ:=μ) hS).trans
    (measureReal_union_le (μ:=μ) _ _)
  have hfinal : μ.real {ω | ε≤|∑ i : Fin r,X i ω|}≤
      2*Real.exp (-2*ε^2/r) := by
    have he : -ε^2/(2*((r:ℝ)*(4⁻¹)))=-2*ε^2/r := by ring
    rw [he] at hupper hlower
    simp only [Finset.sum_neg_distrib] at hsum
    linarith
  rw [hpi,uniformFinite_real] at hfinal
  rw [show p=((Finset.univ.filter (·∈s)).card:ℝ)/Fintype.card α from uniformFinite_real α s] at hR
  simpa only [Set.mem_ofPred_eq,hR] using hfinal


end Pantone
