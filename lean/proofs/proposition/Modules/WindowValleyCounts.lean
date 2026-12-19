import Modules.PaddedCounts

open DyckStep

namespace Pantone

theorem padWindow_valley_two (a b : DyckStep) (z : List DyckStep)
    (hz : 2≤z.length) :
    ValleyAt (padWindow a b (a::z++[b])) (2+if a=D then 1 else 0) ↔
      ValleyAt (a::z++[b]) 2 := by
  unfold padWindow
  have hl : (padFirst a).length = (if a=D then 1 else 0) := by
    cases a <;> rfl
  have ht : (2+if a=D then 1 else 0) < (padFirst a++(a::z++[b])).length := by
    simp only [List.length_append,List.length_cons,hl]
    omega
  rw [valleyAt_append_left _ _ _ ht,
    valleyAt_append_right _ _ _ (by rw [hl]; omega),
    show 2+(if a=D then 1 else 0)-(padFirst a).length=2 by rw [hl]; omega]

theorem paddedRuns_middle_iff (a b : DyckStep) (u d v : ℕ)
    (hv : 0<v) (rs : paddedRunsClass a b u d v) :
    ValleyAt (runsWord rs.1.1) (2+if a=D then 1 else 0) ↔
      (a=U → (rs.1.1.map Prod.fst).head?=some 1) ∧
      (rs.1.1.map Prod.snd).head?=some (if a=U then 1 else 2) := by
  obtain ⟨r,l,h⟩ : ∃ r l, rs.1.1=r::l := by
    cases he : rs.1.1 with
    | nil =>
      have hl := rs.1.2.2.2.2
      simp [he] at hl
    | cons r l => exact ⟨r,l,rfl⟩
  have hp := rs.1.2.1
  rw [h] at hp
  have hlen := rs.1.2.2.2.2
  rw [h,List.length_cons] at hlen
  have hne : l≠[] := by
    intro hnil
    simp [hnil] at hlen
    omega
  have hf := rs.2.1
  rw [h] at hf
  rw [h]
  cases a with
  | U =>
    change ValleyAt (runsWord (r::l)) 2 ↔ _
    rw [runsWord_valley_two_iff r l hp]
    simp [hne]
  | D =>
    have hu : r.1=1 := by simpa using hf rfl
    change ValleyAt (runsWord (r::l)) 3 ↔ _
    rw [runsWord_valley_three_iff r l hp hu]
    simp [hne]

abbrev goodUpClass (a b : DyckStep) (u v : ℕ) :=
  {c : upCompositionClass a b u v // a=U → c.1.blocks.head?=some 1}

abbrev goodDownClass (a b : DyckStep) (d v : ℕ) :=
  {c : downCompositionClass a b d v // c.1.blocks.head?=some (if a=U then 1 else 2)}

theorem middleWord_card_equiv (a b : DyckStep) (u d v : ℕ)
    (hsize : 2≤u+d) (hv : 0<v) :
    Nat.card {z : windowWordClass a b u d v // ValleyAt (a::z.1++[b]) 2} =
      Nat.card (goodUpClass a b u v) * Nat.card (goodDownClass a b d v) := by
  let e := paddedRuns_window_equiv a b u d v
  have he (rs : paddedRunsClass a b u d v) :
      ((a=U → (rs.1.1.map Prod.fst).head?=some 1) ∧
        (rs.1.1.map Prod.snd).head?=some (if a=U then 1 else 2)) ↔
        ValleyAt (a::(e rs).1++[b]) 2 := by
    have h := paddedRuns_middle_iff a b u d v hv rs
    have hw := paddedRuns_window_equiv_word a b u d v rs
    have hlen : (e rs).1.length=u+d := by
      rw [← count_length (e rs).1,(e rs).2.1,(e rs).2.2.1]
    have hsize' : 2≤(paddedRuns_window_equiv a b u d v rs).1.length := by
      change 2≤(e rs).1.length
      omega
    rw [hw,padWindow_valley_two a b _ hsize'] at h
    exact h.symm
  let e' := e.subtypeEquiv
    (p:=fun rs => (a=U → (rs.1.1.map Prod.fst).head?=some 1) ∧
      (rs.1.1.map Prod.snd).head?=some (if a=U then 1 else 2))
    (q:=fun z => ValleyAt (a::z.1++[b]) 2) he
  let f := paddedRuns_composition_equiv a b u d v
  have hf (rs : paddedRunsClass a b u d v) :
      ((a=U → (rs.1.1.map Prod.fst).head?=some 1) ∧
        (rs.1.1.map Prod.snd).head?=some (if a=U then 1 else 2)) ↔
      ((a=U → (f rs).1.1.blocks.head?=some 1) ∧
        (f rs).2.1.blocks.head?=some (if a=U then 1 else 2)) := Iff.rfl
  let f' := f.subtypeEquiv
    (p:=fun rs => (a=U → (rs.1.1.map Prod.fst).head?=some 1) ∧
      (rs.1.1.map Prod.snd).head?=some (if a=U then 1 else 2))
    (q:=fun cs => (a=U → cs.1.1.blocks.head?=some 1) ∧
      cs.2.1.blocks.head?=some (if a=U then 1 else 2)) hf
  let g : {cs : upCompositionClass a b u v × downCompositionClass a b d v //
      (a=U → cs.1.1.blocks.head?=some 1) ∧
      cs.2.1.blocks.head?=some (if a=U then 1 else 2)} ≃
      (goodUpClass a b u v × goodDownClass a b d v) := {
    toFun := fun cs => (⟨cs.1.1,cs.2.1⟩,⟨cs.1.2,cs.2.2⟩)
    invFun := fun cs => ⟨(cs.1.1,cs.2.1),cs.1.2,cs.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [← Nat.card_congr e',Nat.card_congr f',Nat.card_congr g,Nat.card_prod]

end Pantone

namespace Pantone

theorem goodUp_count (a b : DyckStep) (u v : ℕ) (hu : 0<u) (hv : 0<v) :
    Nat.card (goodUpClass a b u v) = (paddedU u b-2).choose (v-1) := by
  let e : goodUpClass a b u v ≃
      {c : Composition (paddedU u b) // c.length=v+1 ∧ c.blocks.head?=some 1} := {
    toFun := fun c => ⟨c.1.1,c.1.2.1,by
      cases a
      · exact c.2 rfl
      · exact c.1.2.2 rfl⟩
    invFun := fun c => ⟨⟨c.1,c.2.1,fun _ => c.2.2⟩,fun _ => c.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e,composition_first_count (by omega) (by unfold paddedU; omega) hv]
  rw [show paddedU u b-1-1=paddedU u b-2 by omega]

theorem goodDown_count_D (a : DyckStep) (d v : ℕ) (hd : 1<d) (hv : 0<v) :
    Nat.card (goodDownClass a D d v) =
      (paddedD d a-(if a=U then 1 else 2)-1).choose (v-1) := by
  let k := if a=U then 1 else 2
  let e : goodDownClass a D d v ≃
      {c : Composition (paddedD d a) // c.length=v+1 ∧ c.blocks.head?=some k} := {
    toFun := fun c => ⟨c.1.1,c.1.2.1,c.2⟩
    invFun := fun c => ⟨⟨c.1,c.2.1,by simp⟩,c.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e,composition_first_count (by cases a <;> simp [k])
    (by cases a <;> simp [k,paddedD] <;> omega) hv]

theorem goodDown_count_U (a : DyckStep) (d v : ℕ) (hd : 2<d) (hv : 1<v) :
    Nat.card (goodDownClass a U d v) =
      (paddedD d a-(if a=U then 1 else 2)-2).choose (v-2) := by
  let k := if a=U then 1 else 2
  let e : goodDownClass a U d v ≃
      {c : Composition (paddedD d a) // c.length=(v-1)+2 ∧
        c.blocks.head?=some k ∧ c.blocks.getLast?=some 1} := {
    toFun := fun c => ⟨c.1.1,by have h:=c.1.2.1; omega,c.2,c.1.2.2 rfl⟩
    invFun := fun c => ⟨⟨c.1,by have h:=c.2.1; omega,fun _ => c.2.2.2⟩,c.2.2.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e,composition_first_last_count (by cases a <;> simp [k])
    (by omega) (by cases a <;> simp [k,paddedD] <;> omega) (by omega)]
  change (paddedD d a-k-1-1).choose (v-1-1) =
    (paddedD d a-k-2).choose (v-2)
  rw [show paddedD d a-k-1-1=paddedD d a-k-2 by omega,
    show v-1-1=v-2 by omega]

theorem middleWord_count (a b : DyckStep) (u d v : ℕ)
    (hu : 0<u) (hd : 2<d) (hv : 1<v) :
    Nat.card {z : windowWordClass a b u d v // ValleyAt (a::z.1++[b]) 2} =
      (paddedU u b-2).choose (v-1) *
      (if b=D then (paddedD d a-(if a=U then 1 else 2)-1).choose (v-1)
       else (paddedD d a-(if a=U then 1 else 2)-2).choose (v-2)) := by
  rw [middleWord_card_equiv a b u d v (by omega) (by omega),goodUp_count a b u v hu (by omega)]
  cases b
  · rw [goodDown_count_U a d v hd hv]; rfl
  · rw [goodDown_count_D a d v (by omega) (by omega)]; rfl


end Pantone
