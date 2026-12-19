import Mathlib

open Filter
open scoped BigOperators Topology

namespace Pantone

def avoids123 (n : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ p i < p j ∧ p j < p k

def derangement (n : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, p i ≠ i

noncomputable def avoiders (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (avoids123 n)

noncomputable def derangingAvoiders (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact (avoiders n).filter (derangement n)

def fixedPoints {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => p i = i)

noncomputable def twoFixedAvoiders (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact (avoiders n).filter (fun p => (fixedPoints p).card = 2)

noncomputable def totalFixed (n : ℕ) : ℝ :=
  ∑ p ∈ avoiders n, ((fixedPoints p).card : ℝ)

theorem three_fixed_forbidden {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : avoids123 n p) : (fixedPoints p).card ≤ 2 := by
  by_contra h'
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < (fixedPoints p).card)
  have hpa : p a = a := (Finset.mem_filter.mp ha).2
  have hpb : p b = b := (Finset.mem_filter.mp hb).2
  have hpc : p c = c := (Finset.mem_filter.mp hc).2
  apply h
  rcases lt_or_gt_of_ne hab with hab' | hba'
  · rcases lt_or_gt_of_ne hbc with hbc' | hcb'
    · exact ⟨a,b,c,hab',hbc',by simpa [hpa,hpb],by simpa [hpb,hpc]⟩
    · rcases lt_or_gt_of_ne hac with hac' | hca'
      · exact ⟨a,c,b,hac',hcb',by simpa [hpa,hpc],by simpa [hpc,hpb]⟩
      · exact ⟨c,a,b,hca',hab',by simpa [hpa,hpc],by simpa [hpa,hpb]⟩
  · rcases lt_or_gt_of_ne hac with hac' | hca'
    · exact ⟨b,a,c,hba',hac',by simpa [hpa,hpb],by simpa [hpa,hpc]⟩
    · rcases lt_or_gt_of_ne hbc with hbc' | hcb'
      · exact ⟨b,c,a,hbc',hca',by simpa [hpb,hpc],by simpa [hpa,hpc]⟩
      · exact ⟨c,b,a,hcb',hba',by simpa [hpb,hpc],by simpa [hpa,hpb]⟩

theorem derangement_iff_card_zero {n : ℕ} (p : Equiv.Perm (Fin n)) :
    derangement n p ↔ (fixedPoints p).card = 0 := by
  simp [derangement, fixedPoints, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem avoiders_nonempty (n : ℕ) : (avoiders n).Nonempty := by
  refine ⟨Fin.revPerm, ?_⟩
  classical
  simp only [avoiders,Finset.mem_filter,Finset.mem_univ,true_and]
  rintro ⟨i,j,k,hij,hjk,hpij,hpjk⟩
  change i.rev < j.rev at hpij
  have hir : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
  exact (lt_asymm hpij hir)

theorem inclusion_exclusion (n : ℕ) :
    ((derangingAvoiders n).card : ℝ) =
      ((avoiders n).card : ℝ) - totalFixed n + ((twoFixedAvoiders n).card : ℝ) := by
  classical
  have hpoint (p : Equiv.Perm (Fin n)) (hp : p ∈ avoiders n) :
      (if derangement n p then (1 : ℝ) else 0) =
      1 - ((fixedPoints p).card : ℝ) + (if (fixedPoints p).card = 2 then 1 else 0) := by
    have h : avoids123 n p := (Finset.mem_filter.mp hp).2
    have hc := three_fixed_forbidden h
    rw [derangement_iff_card_zero]
    interval_cases ht : (fixedPoints p).card <;> norm_num
  have hsum := Finset.sum_congr rfl (fun p hp => hpoint p hp)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hsum
  simpa [totalFixed, derangingAvoiders, twoFixedAvoiders, Finset.sum_ite,
    Finset.sum_const, nsmul_eq_mul] using hsum

theorem ratio_decomposition (n : ℕ) :
    ((derangingAvoiders n).card : ℝ) / ((avoiders n).card : ℝ) =
      1 - totalFixed n / ((avoiders n).card : ℝ) +
        ((twoFixedAvoiders n).card : ℝ) / ((avoiders n).card : ℝ) := by
  have hn : ((avoiders n).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (avoiders_nonempty n))
  rw [inclusion_exclusion,add_div,sub_div,div_self hn]

end Pantone
