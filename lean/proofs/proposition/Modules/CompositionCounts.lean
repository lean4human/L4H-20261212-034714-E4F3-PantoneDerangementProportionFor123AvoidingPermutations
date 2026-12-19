import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace Pantone

theorem compositionAsSet_card_boundaries {n : ℕ} (hn : 0<n)
    (s : Finset (Fin (n-1))) :
    ((compositionAsSetEquiv n).symm s).boundaries.card = s.card+2 := by
  let emb : Fin (n-1) ↪ Fin (n+1) :=
    ⟨fun i => ⟨i.val+1, by have := i.isLt; omega⟩, by
      intro i j h
      apply Fin.ext
      have hv := congrArg Fin.val h
      change i.val+1=j.val+1 at hv
      omega⟩
  have he : ((compositionAsSetEquiv n).symm s).boundaries =
      insert 0 (insert (Fin.last n) (s.map emb)) := by
    ext i
    change i ∈ {i : Fin n.succ | i=0 ∨ i=Fin.last n ∨
      ∃ (j : Fin (n-1)) (_hj : j∈s), i.val=j.val+1}.toFinset ↔ _
    simp only [Set.toFinset_ofPred, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_map, exists_prop]
    constructor
    · rintro (h | h | ⟨j,hj,he⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j,hj,Fin.ext he.symm⟩)
    · rintro (h | h | ⟨j,hj,he⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j,hj,(congrArg Fin.val he).symm⟩)
  have hlast : Fin.last n ∉ s.map emb := by
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
    have hv := congrArg Fin.val hj
    change j.val+1=n at hv
    have := j.isLt
    omega
  have hzero : (0 : Fin (n+1)) ∉ insert (Fin.last n) (s.map emb) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · have hv := congrArg Fin.val h
      change 0=n at hv
      omega
    · obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
      have hv := congrArg Fin.val hj
      change j.val+1=0 at hv
      omega
  rw [he, Finset.card_insert_of_notMem hzero, Finset.card_insert_of_notMem hlast,
    Finset.card_map]

theorem compositionLength_card_set {n : ℕ} (hn : 0<n) (c : Composition n) :
    ((compositionAsSetEquiv n) ((compositionEquiv n) c)).card + 1 = c.length := by
  let s := (compositionAsSetEquiv n) ((compositionEquiv n) c)
  have h := compositionAsSet_card_boundaries hn s
  have hs : (compositionAsSetEquiv n).symm s = (compositionEquiv n) c := by
    simp [s]
  rw [hs, CompositionAsSet.card_boundaries_eq_succ_length] at h
  change c.toCompositionAsSet.length+1 = s.card+2 at h
  rw [Composition.toCompositionAsSet_length] at h
  change s.card+1=c.length
  omega

theorem composition_count {n r : ℕ} (hn : 0<n) (hr : 0<r) :
    Nat.card {c : Composition n // c.length=r} = (n-1).choose (r-1) := by
  classical
  let e := (compositionEquiv n).trans (compositionAsSetEquiv n)
  have he : ∀ c : Composition n, c.length=r ↔ e c ∈
      (Finset.univ : Finset (Fin (n-1))).powersetCard (r-1) := by
    intro c
    have h := compositionLength_card_set hn c
    rw [Finset.mem_powersetCard]
    have hcard : (e c).card+1=c.length := h
    simp only [Finset.subset_univ, true_and]
    omega
  let f := e.subtypeEquiv he
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end Pantone

namespace Pantone

def compositionFirstCons {n r k : ℕ} (hk : 0<k) (hkn : k≤n) :
    {c : Composition (n-k) // c.length=r} →
      {c : Composition n // c.length=r+1 ∧ c.blocks.head?=some k} :=
  fun c => ⟨⟨k::c.1.blocks, by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hk
    · exact c.1.blocks_pos hi, by simp; omega⟩, by
    constructor
    · change c.1.blocks.length+1=r+1
      exact congrArg (·+1) c.2
    · rfl⟩

theorem compositionFirstCons_bijective {n r k : ℕ} (hk : 0<k) (hkn : k≤n) :
    Function.Bijective (compositionFirstCons (n:=n) (r:=r) hk hkn) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    apply Composition.ext
    have h := congrArg (fun c : {c : Composition n // c.length=r+1 ∧ c.blocks.head?=some k} =>
      c.1.blocks) hab
    exact (List.cons.inj h).2
  · intro c
    obtain ⟨l, hl⟩ : ∃ l, c.1.blocks=k::l := by
      cases he : c.1.blocks with
      | nil =>
        have h := c.2.2
        simp [he] at h
      | cons b l =>
        have h := c.2.2
        rw [he] at h
        simp at h
        exact ⟨l,by rw [h]⟩
    have hsum : l.sum=n-k := by
      have h := c.1.blocks_sum
      rw [hl,List.sum_cons] at h
      omega
    let d : Composition (n-k) := ⟨l,by
      intro i hi
      apply c.1.blocks_pos
      rw [hl]
      exact List.mem_cons_of_mem _ hi,hsum⟩
    have hlen : d.length=r := by
      have h := c.2.1
      change c.1.blocks.length=r+1 at h
      rw [hl,List.length_cons] at h
      exact Nat.add_right_cancel h
    refine ⟨⟨d,hlen⟩,?_⟩
    apply Subtype.ext
    apply Composition.ext
    exact hl.symm

theorem composition_first_count {n r k : ℕ} (hk : 0<k) (hkn : k<n) (hr : 0<r) :
    Nat.card {c : Composition n // c.length=r+1 ∧ c.blocks.head?=some k} =
      (n-k-1).choose (r-1) := by
  have e := Equiv.ofBijective _ (compositionFirstCons_bijective (n:=n) (r:=r) hk hkn.le)
  rw [← Nat.card_congr e, composition_count (by omega : 0<n-k) hr]


end Pantone

namespace Pantone

def compositionReverse (n : ℕ) : Composition n ≃ Composition n where
  toFun c := ⟨c.blocks.reverse,by intro i hi; exact c.blocks_pos (by simpa using hi),by simp⟩
  invFun c := ⟨c.blocks.reverse,by intro i hi; exact c.blocks_pos (by simpa using hi),by simp⟩
  left_inv c := by ext; simp
  right_inv c := by ext; simp

theorem composition_last_count {n r k : ℕ} (hk : 0<k) (hkn : k<n) (hr : 0<r) :
    Nat.card {c : Composition n // c.length=r+1 ∧ c.blocks.getLast?=some k} =
      (n-k-1).choose (r-1) := by
  let e := compositionReverse n
  have he (c : Composition n) :
      (c.length=r+1 ∧ c.blocks.getLast?=some k) ↔
        (e c).length=r+1 ∧ (e c).blocks.head?=some k := by
    change (c.blocks.length=r+1 ∧ c.blocks.getLast?=some k) ↔
      (c.blocks.reverse.length=r+1 ∧ c.blocks.reverse.head?=some k)
    rw [List.length_reverse,List.head?_reverse]
  let f := e.subtypeEquiv (p:=fun c => c.length=r+1 ∧ c.blocks.getLast?=some k)
    (q:=fun c => c.length=r+1 ∧ c.blocks.head?=some k) he
  rw [Nat.card_congr f,composition_first_count hk hkn hr]

theorem composition_first_last_count {n r k l : ℕ}
    (hk : 0<k) (hl : 0<l) (hkn : k+l<n) (hr : 0<r) :
    Nat.card {c : Composition n // c.length=r+2 ∧ c.blocks.head?=some k ∧
      c.blocks.getLast?=some l} = (n-k-l-1).choose (r-1) := by
  have hkn' : k≤n := by omega
  let e := Equiv.ofBijective _ (compositionFirstCons_bijective (n:=n) (r:=r+1) hk hkn')
  have he (c : {c : Composition (n-k) // c.length=r+1}) :
      c.1.blocks.getLast?=some l ↔ (e c).1.blocks.getLast?=some l := by
    change c.1.blocks.getLast?=some l ↔ (k::c.1.blocks).getLast?=some l
    have hne : c.1.blocks≠[] := by
      intro h
      have hl' := c.2
      change c.1.blocks.length=r+1 at hl'
      rw [h] at hl'
      simp at hl'
    rw [List.getLast?_cons_of_ne_nil hne]
  let e' := e.subtypeEquiv (p:=fun c => c.1.blocks.getLast?=some l)
    (q:=fun c => c.1.blocks.getLast?=some l) he
  let f₁ : {c : {c : Composition (n-k) // c.length=r+1} // c.1.blocks.getLast?=some l} ≃
      {c : Composition (n-k) // c.length=r+1 ∧ c.blocks.getLast?=some l} := {
    toFun := fun c => ⟨c.1.1,c.1.2,c.2⟩
    invFun := fun c => ⟨⟨c.1,c.2.1⟩,c.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let f₂ : {c : {c : Composition n // c.length=(r+1)+1 ∧ c.blocks.head?=some k} //
      c.1.blocks.getLast?=some l} ≃
      {c : Composition n // c.length=r+2 ∧ c.blocks.head?=some k ∧ c.blocks.getLast?=some l} := {
    toFun := fun c => ⟨c.1.1,c.1.2.1,c.1.2.2,c.2⟩
    invFun := fun c => ⟨⟨c.1,c.2.1,c.2.2.1⟩,c.2.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Nat.card_congr f₂,← Nat.card_congr e',Nat.card_congr f₁,
    composition_last_count hl (by omega : l<n-k) hr]


end Pantone
