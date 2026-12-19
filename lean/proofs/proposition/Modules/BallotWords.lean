import Modules.ValleyRuns

open DyckStep

namespace Pantone

abbrev BallotWord (u d : ℕ) :=
  {w : List DyckStep // w.count U=u ∧ w.count D=d ∧ Nonnegative w}

noncomputable def ballotCount (u d : ℕ) := Nat.card (BallotWord u d)

theorem ballot_length {u d : ℕ} (w : BallotWord u d) : w.1.length=u+d := by
  rw [←count_length w.1,w.2.1,w.2.2.1]

local instance : Finite DyckStep := Finite.of_injective (fun a : DyckStep => a == U) (by
  intro a b h
  cases a <;> cases b <;> simp_all)

instance ballotWordFinite (u d : ℕ) : Finite (BallotWord u d) := by
  let f : BallotWord u d → (Fin (u+d) → DyckStep) := fun w i =>
    w.1[i.val]'(by rw [ballot_length]; exact i.isLt)
  apply Finite.of_injective f
  intro a b h
  apply Subtype.ext
  apply List.ext_getElem
  · rw [ballot_length a,ballot_length b]
  · intro i ha hb
    have hi : i<u+d := by rwa [ballot_length a] at ha
    exact congrFun h ⟨i,hi⟩

theorem ballot_counts_le {u d : ℕ} (w : BallotWord u d) : d≤u := by
  have h := w.2.2.2 w.1.length
  rw [List.take_length,w.2.1,w.2.2.1] at h
  exact h

theorem ballotCount_empty {u d : ℕ} (h : u<d) : ballotCount u d=0 := by
  have : IsEmpty (BallotWord u d) := ⟨fun w => (not_le_of_gt h (ballot_counts_le w)).elim⟩
  exact Nat.card_of_isEmpty

theorem ballotCount_zero (u : ℕ) : ballotCount u 0=1 := by
  let w : BallotWord u 0 := ⟨List.replicate u U,by simp,by simp,by
    intro k
    simp [List.take_replicate]⟩
  let : Unique (BallotWord u 0) :=
    { default := w
      uniq := by
        intro a
        apply Subtype.ext
        have h : ∀ x∈a.1, x=U := by
          intro x hx
          cases x
          · rfl
          · have hc : 0<a.1.count D := List.count_pos_iff.mpr hx
            rw [a.2.2.1] at hc
            omega
        have he := List.eq_replicate_of_mem h
        rw [ballot_length a,Nat.add_zero] at he
        exact he }
  exact Nat.card_unique

theorem nonnegative_snoc {w : List DyckStep} {a : DyckStep} :
    Nonnegative (w++[a]) ↔ Nonnegative w ∧
      (w++[a]).count D≤(w++[a]).count U := by
  constructor
  · intro h
    have hb : PrefixBalance 0 0 (w++[a]) := by simpa [PrefixBalance,Nonnegative] using h
    refine ⟨by simpa [PrefixBalance,Nonnegative] using (prefixBalance_append _ _ _ _).mp hb |>.1,?_⟩
    have hlast := h (w++[a]).length
    rw [List.take_length] at hlast
    exact hlast
  · rintro ⟨h,hl⟩ k
    by_cases hk : k≤w.length
    · rw [List.take_append_of_le_length hk]
      exact h k
    · rw [List.take_of_length_le (by simp; omega)]
      exact hl

def ballotSnocU {u d : ℕ} (w : BallotWord u d) : BallotWord (u+1) d := by
  refine ⟨w.1++[U],by simp [List.count_append,w.2.1],
    by simp [List.count_append,w.2.2.1],?_⟩
  rw [nonnegative_snoc]
  refine ⟨w.2.2.2,?_⟩
  simp [List.count_append,w.2.1,w.2.2.1]
  have := ballot_counts_le w
  omega

def ballotSnocD {u d : ℕ} (h : d+1≤u) (w : BallotWord u d) : BallotWord u (d+1) := by
  refine ⟨w.1++[D],by simp [List.count_append,w.2.1],
    by simp [List.count_append,w.2.2.1],?_⟩
  rw [nonnegative_snoc]
  refine ⟨w.2.2.2,?_⟩
  simpa [List.count_append,w.2.1,w.2.2.1] using h

noncomputable def ballotSnocEquiv (u d : ℕ) (h : d+1≤u+1) :
    BallotWord u (d+1) ⊕ BallotWord (u+1) d ≃ BallotWord (u+1) (d+1) := by
  let f : BallotWord u (d+1) ⊕ BallotWord (u+1) d → BallotWord (u+1) (d+1) :=
    Sum.elim ballotSnocU (ballotSnocD h)
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have he' : a.1++[U]=b.1++[U] := congrArg Subtype.val he
        exact congrArg Sum.inl (Subtype.ext ((List.append_left_inj [U]).mp he'))
      | inr b =>
        have he' : a.1++[U]=b.1++[D] := congrArg Subtype.val he
        have hl := congrArg List.getLast? he'
        simp at hl
    | inr a =>
      cases b with
      | inl b =>
        have he' : a.1++[D]=b.1++[U] := congrArg Subtype.val he
        have hl := congrArg List.getLast? he'
        simp at hl
      | inr b =>
        have he' : a.1++[D]=b.1++[D] := congrArg Subtype.val he
        exact congrArg Sum.inr (Subtype.ext ((List.append_left_inj [D]).mp he'))
  · intro w
    have hne : w.1≠[] := by
      intro h
      have hu := w.2.1
      simp [h] at hu
    obtain ⟨l,a,he⟩ : ∃ l a, w.1=l++[a] :=
      ⟨w.1.dropLast,w.1.getLast hne,(List.dropLast_concat_getLast hne).symm⟩
    have hu := w.2.1
    have hd := w.2.2.1
    have hb := w.2.2.2
    rw [he,nonnegative_snoc] at hb
    rw [he,List.count_append] at hu hd
    cases a with
    | U =>
      simp at hu hd
      let z : BallotWord u (d+1) := ⟨l,by omega,hd,hb.1⟩
      exact ⟨Sum.inl z,Subtype.ext he.symm⟩
    | D =>
      simp at hu hd
      let z : BallotWord (u+1) d := ⟨l,hu,by omega,hb.1⟩
      exact ⟨Sum.inr z,Subtype.ext he.symm⟩

theorem ballotCount_recurrence (u d : ℕ) (h : d≤u) :
    ballotCount (u+1) (d+1)=ballotCount u (d+1)+ballotCount (u+1) d := by
  unfold ballotCount
  rw [← Nat.card_congr (ballotSnocEquiv u d (by omega)),Nat.card_sum]


end Pantone
