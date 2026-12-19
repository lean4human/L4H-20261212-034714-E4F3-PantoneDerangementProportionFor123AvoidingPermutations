import Mathlib

open scoped BigOperators

namespace Pantone

theorem card_fiber_error {α β : Type*} [DecidableEq β] (s : Finset α) (key : α→β)
    (P Q : α→Prop) [DecidablePred P] [DecidablePred Q]
    (good : β→Prop) [DecidablePred good] (ε c : ℝ)
    (hε : 0≤ε) (hc₀ : 0≤c) (hc₁ : c≤1)
    (hgood : ∀ b ∈ s.image key, good b →
      |((s.filter P).filter (fun a => key a=b)).card -
        c*((s.filter Q).filter (fun a => key a=b)).card| ≤
        ε*(s.filter (fun a => key a=b)).card) :
    |(s.filter P).card-c*(s.filter Q).card| ≤
      ε*s.card+(s.filter (fun a => ¬good (key a))).card := by
  classical
  let K := s.image key
  let F := fun b => s.filter (fun a => key a=b)
  let A := fun b => (s.filter P).filter (fun a => key a=b)
  let B := fun b => (s.filter Q).filter (fun a => key a=b)
  have hsum (t : Finset α) (ht : t ⊆ s) :
      (t.card:ℝ) = ∑ b∈K, ((t.filter (fun a => key a=b)).card:ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f:=key) (t:=K)
      (fun a ha => Finset.mem_image_of_mem key (ht ha)))
  have hA : ((s.filter P).card:ℝ)=∑ b∈K,((A b).card:ℝ) := hsum _ (Finset.filter_subset _ _)
  have hB : ((s.filter Q).card:ℝ)=∑ b∈K,((B b).card:ℝ) := hsum _ (Finset.filter_subset _ _)
  have hF : (s.card:ℝ)=∑ b∈K,((F b).card:ℝ) := hsum s (by intro a ha; exact ha)
  have hbad : ((s.filter (fun a => ¬good (key a))).card:ℝ) =
      ∑ b∈K, if good b then 0 else ((F b).card:ℝ) := by
    have he : (s.filter (fun a => ¬good (key a))) =
        s.filter (fun a => key a∈K.filter (fun b => ¬good b)) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha,hg⟩
        exact ⟨ha,Finset.mem_image_of_mem key ha,hg⟩
      · rintro ⟨ha,_,hg⟩
        exact ⟨ha,hg⟩
    rw [he,← Finset.sum_card_fiberwise_eq_card_filter s (K.filter (fun b => ¬good b)) key]
    push_cast
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hg : good b <;> simp [hg,F]
  have hbound : ∀ b∈K, |((A b).card:ℝ)-c*(B b).card| ≤
      ε*(F b).card+(if good b then (0:ℝ) else ((F b).card:ℝ)) := by
    intro b hb
    by_cases hg : good b
    · simpa [hg,A,B,F] using hgood b hb hg
    · have hAsub : A b ⊆ F b := by
        intro a ha
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,
          (Finset.mem_filter.mp ha).2⟩
      have hBsub : B b ⊆ F b := by
        intro a ha
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,
          (Finset.mem_filter.mp ha).2⟩
      have hAc : ((A b).card:ℝ)≤(F b).card := by exact_mod_cast Finset.card_le_card hAsub
      have hBc : ((B b).card:ℝ)≤(F b).card := by exact_mod_cast Finset.card_le_card hBsub
      have hnon : 0≤((F b).card:ℝ) := by positivity
      have hAp : 0≤((A b).card:ℝ) := by positivity
      have hBp : 0≤((B b).card:ℝ) := by positivity
      have hBc' : c*(B b).card≤(F b).card := by
        calc
          _ ≤ (1:ℝ)*((B b).card:ℝ) := mul_le_mul_of_nonneg_right hc₁ hBp
          _ = ((B b).card:ℝ) := one_mul _
          _ ≤ _ := hBc
      have hε' : 0≤ε*(F b).card := mul_nonneg hε hnon
      have h : |((A b).card:ℝ)-c*(B b).card|≤(F b).card := by
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg hc₀ hBp]
      simp only [hg,ite_false]
      linarith
  rw [hA,hB,hF,hbad,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hbound)


end Pantone
