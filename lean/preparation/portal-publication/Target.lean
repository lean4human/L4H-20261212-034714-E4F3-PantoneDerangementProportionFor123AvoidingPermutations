import Mathlib

noncomputable def wishpool_target_prop : Prop := by
  classical
  let avoids123 (n : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
    ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ p i < p j ∧ p j < p k
  let derangement (n : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
    ∀ i : Fin n, p i ≠ i
  let avoiders (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (avoids123 n)
  let derangingAvoiders (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
    (avoiders n).filter (derangement n)
  exact Filter.Tendsto
    (fun n : ℕ => ((derangingAvoiders n).card : ℝ) / ((avoiders n).card : ℝ))
    Filter.atTop (nhds ((9 : ℝ) / 16))
