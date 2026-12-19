import Modules.PaddedRuns

open DyckStep

namespace Pantone

abbrev upCompositionClass (a b : DyckStep) (u v : ℕ) :=
  {c : Composition (paddedU u b) // c.length=v+1 ∧
    (a=D → c.blocks.head?=some 1)}

abbrev downCompositionClass (a b : DyckStep) (d v : ℕ) :=
  {c : Composition (paddedD d a) // c.length=v+1 ∧
    (b=U → c.blocks.getLast?=some 1)}

def paddedRuns_composition_equiv (a b : DyckStep) (u d v : ℕ) :
    paddedRunsClass a b u d v ≃
      (upCompositionClass a b u v × downCompositionClass a b d v) := by
  let e := runPairEquiv (paddedU u b) (paddedD d a) (v+1)
  let f : {cs : ({c : Composition (paddedU u b) // c.length=v+1} ×
      {c : Composition (paddedD d a) // c.length=v+1}) //
      (a=D → cs.1.1.blocks.head?=some 1) ∧ (b=U → cs.2.1.blocks.getLast?=some 1)} ≃
      (upCompositionClass a b u v × downCompositionClass a b d v) := {
    toFun := fun cs => (⟨cs.1.1.1,cs.1.1.2,cs.2.1⟩,⟨cs.1.2.1,cs.1.2.2,cs.2.2⟩)
    invFun := fun cs => ⟨(⟨cs.1.1,cs.1.2.1⟩,⟨cs.2.1,cs.2.2.1⟩),cs.1.2.2,cs.2.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  let g := e.subtypeEquiv
    (p:=fun rs => (a=D → (rs.1.map Prod.fst).head?=some 1) ∧
      (b=U → (rs.1.map Prod.snd).getLast?=some 1))
    (q:=fun cs => (a=D → cs.1.1.blocks.head?=some 1) ∧
      (b=U → cs.2.1.blocks.getLast?=some 1)) (by intro rs; rfl)
  exact g.trans f

theorem upComposition_count_U {b : DyckStep} (u v : ℕ) :
    Nat.card (upCompositionClass U b u v) = (paddedU u b-1).choose v := by
  let e : upCompositionClass U b u v ≃ {c : Composition (paddedU u b) // c.length=v+1} := {
    toFun := fun c => ⟨c.1,c.2.1⟩
    invFun := fun c => ⟨c.1,c.2,by simp⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e,composition_count (by unfold paddedU; omega) (by omega)]
  simp

theorem upComposition_count_D {b : DyckStep} (u v : ℕ) (hu : 0<u) (hv : 0<v) :
    Nat.card (upCompositionClass D b u v) = (paddedU u b-2).choose (v-1) := by
  let e : upCompositionClass D b u v ≃
      {c : Composition (paddedU u b) // c.length=v+1 ∧ c.blocks.head?=some 1} := {
    toFun := fun c => ⟨c.1,c.2.1,c.2.2 rfl⟩
    invFun := fun c => ⟨c.1,c.2.1,fun _ => c.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e,composition_first_count (by omega) (by unfold paddedU; omega) hv]
  rw [show paddedU u b-1-1=paddedU u b-2 by omega]

theorem downComposition_count_D {a : DyckStep} (d v : ℕ) :
    Nat.card (downCompositionClass a D d v) = (paddedD d a-1).choose v := by
  let e : downCompositionClass a D d v ≃ {c : Composition (paddedD d a) // c.length=v+1} := {
    toFun := fun c => ⟨c.1,c.2.1⟩
    invFun := fun c => ⟨c.1,c.2,by simp⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e,composition_count (by unfold paddedD; omega) (by omega)]
  simp

theorem downComposition_count_U {a : DyckStep} (d v : ℕ) (hd : 0<d) (hv : 0<v) :
    Nat.card (downCompositionClass a U d v) = (paddedD d a-2).choose (v-1) := by
  let e : downCompositionClass a U d v ≃
      {c : Composition (paddedD d a) // c.length=v+1 ∧ c.blocks.getLast?=some 1} := {
    toFun := fun c => ⟨c.1,c.2.1,c.2.2 rfl⟩
    invFun := fun c => ⟨c.1,c.2.1,fun _ => c.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e,composition_last_count (by omega) (by unfold paddedD; omega) hv]
  rw [show paddedD d a-1-1=paddedD d a-2 by omega]

theorem windowWord_count (a b : DyckStep) (u d v : ℕ)
    (hu : 0<u) (hd : 0<d) (hv : 0<v) :
    Nat.card (windowWordClass a b u d v) =
    (if a=U then (paddedU u b-1).choose v else (paddedU u b-2).choose (v-1)) *
    (if b=D then (paddedD d a-1).choose v else (paddedD d a-2).choose (v-1)) := by
  rw [← Nat.card_congr (paddedRuns_window_equiv a b u d v),
    Nat.card_congr (paddedRuns_composition_equiv a b u d v),Nat.card_prod]
  cases a <;> cases b
  · rw [upComposition_count_U,downComposition_count_U _ _ hd hv]; rfl
  · rw [upComposition_count_U,downComposition_count_D]; rfl
  · rw [upComposition_count_D _ _ hu hv,downComposition_count_U _ _ hd hv]; rfl
  · rw [upComposition_count_D _ _ hu hv,downComposition_count_D]; rfl


end Pantone
