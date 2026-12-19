import Mathlib

namespace Pantone

def avoids321 (n : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ p j < p i ∧ p k < p j

theorem late_small_of_excedance {n : ℕ} (p : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : j < p j) : ∃ k, j < k ∧ p k ≤ j := by
  classical
  by_contra h
  push Not at h
  have hsub : (Finset.Iic j).image p.symm ⊆ Finset.Iio j := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
    have hxle := Finset.mem_Iic.mp hx
    apply Finset.mem_Iio.mpr
    by_contra hn
    have hle : j ≤ p.symm x := le_of_not_gt hn
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hh := h _ hlt
      rw [p.apply_symm_apply] at hh
      exact (not_lt_of_ge hxle) hh
    · have heq' := congrArg p heq
      rw [p.apply_symm_apply] at heq'
      exact not_lt_of_ge hxle (heq' ▸ hj)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ p.symm.injective, Fin.card_Iic, Fin.card_Iio] at hc
  omega

theorem early_large_of_nonexcedance {n : ℕ} (p : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hpi : p i ≤ i) (hpji : p j < p i) :
    ∃ k, k < i ∧ p i < p k := by
  classical
  by_contra h
  push Not at h
  have hsub : (Finset.Iic i).image p ⊆ (Finset.Iic (p i)).erase (p j) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    have hki := Finset.mem_Iic.mp hk
    apply Finset.mem_erase.mpr
    refine ⟨fun hkj => (not_lt_of_ge hki) ((p.injective hkj) ▸ hij), ?_⟩
    exact Finset.mem_Iic.mpr (by
      rcases lt_or_eq_of_le hki with hlt | rfl
      · exact h _ hlt
      · exact le_rfl)
  have hmem : p j ∈ Finset.Iic (p i) := Finset.mem_Iic.mpr (le_of_lt hpji)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ p.injective, Finset.card_erase_of_mem hmem,
    Fin.card_Iic, Fin.card_Iic] at hc
  have hh : (p i).val ≤ i.val := hpi
  omega

theorem excedances_increasing {n : ℕ} {p : Equiv.Perm (Fin n)} (h : avoids321 n p)
    {i j : Fin n} (hij : i < j) (_hi : i < p i) (hj : j < p j) : p i < p j := by
  by_contra hn
  have hne : p i ≠ p j := fun he => (ne_of_lt hij) (p.injective he)
  have hji : p j < p i := lt_of_le_of_ne (le_of_not_gt hn) hne.symm
  obtain ⟨k,hjk,hpk⟩ := late_small_of_excedance p hj
  exact h ⟨i,j,k,hij,hjk,hji,lt_of_le_of_lt hpk hj⟩

theorem nonexcedances_increasing {n : ℕ} {p : Equiv.Perm (Fin n)} (h : avoids321 n p)
    {i j : Fin n} (hij : i < j) (hi : p i ≤ i) (_hj : p j ≤ j) : p i < p j := by
  by_contra hn
  have hne : p i ≠ p j := fun he => (ne_of_lt hij) (p.injective he)
  have hji : p j < p i := lt_of_le_of_ne (le_of_not_gt hn) hne.symm
  obtain ⟨k,hki,hpk⟩ := early_large_of_nonexcedance p hij hi hji
  exact h ⟨k,i,j,hki,hij,hpk,hji⟩

theorem avoids321_iff_two_increasing {n : ℕ} {p : Equiv.Perm (Fin n)} :
    avoids321 n p ↔
      (∀ i j : Fin n, i < j → i < p i → j < p j → p i < p j) ∧
      (∀ i j : Fin n, i < j → p i ≤ i → p j ≤ j → p i < p j) := by
  constructor
  · intro h
    exact ⟨fun _ _ hij hi hj => excedances_increasing h hij hi hj,
      fun _ _ hij hi hj => nonexcedances_increasing h hij hi hj⟩
  · rintro ⟨he,hn⟩ ⟨i,j,k,hij,hjk,hpji,hpkj⟩
    by_cases hi : i < p i <;> by_cases hj : j < p j <;> by_cases hk : k < p k
    all_goals first
      | exact (lt_asymm hpji (he i j hij hi hj))
      | exact (lt_asymm hpkj (he j k hjk hj hk))
      | exact (lt_asymm (hpkj.trans hpji) (he i k (hij.trans hjk) hi hk))
      | exact (lt_asymm hpji (hn i j hij (le_of_not_gt hi) (le_of_not_gt hj)))
      | exact (lt_asymm hpkj (hn j k hjk (le_of_not_gt hj) (le_of_not_gt hk)))
      | exact (lt_asymm (hpkj.trans hpji) (hn i k (hij.trans hjk) (le_of_not_gt hi) (le_of_not_gt hk)))

end Pantone
