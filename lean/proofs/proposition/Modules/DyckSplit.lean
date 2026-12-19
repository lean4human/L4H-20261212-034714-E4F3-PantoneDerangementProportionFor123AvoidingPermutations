import Modules.BinomialBounds

open DyckStep

namespace Pantone

def swapStep : DyckStep → DyckStep
  | U => D
  | D => U

def reverseSwap (w : List DyckStep) := w.reverse.map swapStep

theorem swapStep_involutive : Function.Involutive swapStep := by
  intro a
  cases a <;> rfl

theorem map_swap_count (w : List DyckStep) :
    (w.map swapStep).count U=w.count D ∧ (w.map swapStep).count D=w.count U := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp [swapStep,ih.1,ih.2]

theorem reverseSwap_count (w : List DyckStep) :
    (reverseSwap w).count U=w.count D ∧ (reverseSwap w).count D=w.count U := by
  simpa [reverseSwap] using map_swap_count w.reverse

theorem reverseSwap_involutive : Function.Involutive reverseSwap := by
  intro w
  unfold reverseSwap
  rw [← List.map_reverse,List.reverse_reverse,List.map_map]
  have h : swapStep ∘ swapStep = id := funext swapStep_involutive
  rw [h,List.map_id]

theorem reverseSwap_nonnegative (w : List DyckStep)
    (hb : Balanced w) (hn : Nonnegative w) :
    Nonnegative (reverseSwap w) := by
  intro i
  unfold reverseSwap
  rw [← List.map_take,List.take_reverse]
  have hc := map_swap_count (w.drop (w.length-i)).reverse
  rw [hc.1,hc.2,List.count_reverse,List.count_reverse]
  have h := hn (w.length-i)
  have he := congrArg (List.count U) (List.take_append_drop (w.length-i) w)
  have he' := congrArg (List.count D) (List.take_append_drop (w.length-i) w)
  rw [List.count_append] at he he'
  unfold Balanced at hb
  omega

theorem dyckN_counts {n : ℕ} (w : DyckN n) :
    w.1.toList.count U=n ∧ w.1.toList.count D=n :=
  ⟨w.2,w.1.count_U_eq_count_D.symm.trans w.2⟩

theorem prefix_nonnegative {w : List DyckStep} (h : Nonnegative w) (k : ℕ) :
    Nonnegative (w.take k) := by
  intro i
  rw [List.take_take]
  exact h _

theorem reverseSwap_drop_take (w : List DyckStep) (k : ℕ) :
    reverseSwap (w.drop k)=(reverseSwap w).take (w.length-k) := by
  simp [reverseSwap,List.reverse_drop,List.map_take]

abbrev DyckPrefixCount (n k u d : ℕ) :=
  {w : DyckN n // (w.1.toList.take k).count U=u ∧ (w.1.toList.take k).count D=d}

def dyckSplitInjection (n k u d : ℕ) (w : DyckPrefixCount n k u d) :
    BallotWord u d × BallotWord (n-d) (n-u) := by
  let p := w.1.1.toList.take k
  let q := w.1.1.toList.drop k
  have hu := (dyckN_counts w.1).1
  have hd := (dyckN_counts w.1).2
  have hs : p++q=w.1.1.toList := List.take_append_drop _ _
  rw [←hs,List.count_append] at hu hd
  have hpu : p.count U=u := w.2.1
  have hpd : p.count D=d := w.2.2
  have hqu : q.count U=n-u := by omega
  have hqd : q.count D=n-d := by omega
  refine (⟨p,hpu,hpd,prefix_nonnegative w.1.1.count_D_le_count_U k⟩,
    ⟨reverseSwap q,(reverseSwap_count q).1.trans hqd,(reverseSwap_count q).2.trans hqu,?_⟩)
  change Nonnegative (reverseSwap (w.1.1.toList.drop k))
  rw [reverseSwap_drop_take]
  exact prefix_nonnegative (reverseSwap_nonnegative _ w.1.1.count_U_eq_count_D
    w.1.1.count_D_le_count_U) _

theorem dyckSplit_injective (n k u d : ℕ) :
    Function.Injective (dyckSplitInjection n k u d) := by
  intro x y h
  have hp := congrArg (fun v : BallotWord u d × BallotWord (n-d) (n-u) => v.1.1) h
  have hq := congrArg (fun v : BallotWord u d × BallotWord (n-d) (n-u) => v.2.1) h
  change x.1.1.toList.take k = y.1.1.toList.take k at hp
  change reverseSwap (x.1.1.toList.drop k) = reverseSwap (y.1.1.toList.drop k) at hq
  have hdrop := reverseSwap_involutive.injective hq
  apply Subtype.ext
  apply Subtype.ext
  apply DyckWord.ext
  rw [←List.take_append_drop k x.1.1.toList, hp, hdrop, List.take_append_drop]

theorem dyckSplit_card_bound (n k u d : ℕ) :
    Nat.card (DyckPrefixCount n k u d)≤ballotCount u d * ballotCount (n-d) (n-u) := by
  unfold ballotCount
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ (dyckSplit_injective n k u d)


end Pantone
