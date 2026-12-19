import Modules.FirstMomentBridge
import Modules.BJSRuns

open Filter DyckStep
open scoped BigOperators Topology

namespace Pantone

theorem complement_involutive {n : ℕ} : Function.Involutive (complement (n:=n)) := by
  intro p
  ext i
  simp [complement]

def complementEquiv (n : ℕ) :
    {p : Equiv.Perm (Fin n) // avoids123 n p} ≃
      {p : Equiv.Perm (Fin n) // avoids321 n p} where
  toFun p := ⟨complement p.1,(complement_avoid p.1).mp p.2⟩
  invFun p := ⟨complement p.1, by
    apply (complement_avoid (complement p.1)).mpr
    rw [complement_involutive]
    exact p.2⟩
  left_inv p := Subtype.ext (complement_involutive p.1)
  right_inv p := Subtype.ext (complement_involutive p.1)

noncomputable def bjsEquiv (n : ℕ) :
    {p : Equiv.Perm (Fin n) // avoids123 n p} ≃ DyckN n :=
  ((complementEquiv n).trans (BJSData.permEquiv n)).trans (BJSData.dyckEquiv n)

theorem catalan_count : CatalanCount := by
  classical
  intro n
  have e : (avoiders n : Type) ≃ {p : Equiv.Perm (Fin n) // avoids123 n p} :=
    Equiv.subtypeEquivRight (by intro p; simp [avoiders])
  have h := Nat.card_congr (e.trans (bjsEquiv n))
  simpa [Nat.card_eq_fintype_card,dyckN_card] using h

theorem strictSmall_iff_valley {m : ℕ}
    (p : {p : Equiv.Perm (Fin (m+1)) // avoids123 (m+1) p}) :
    strictSmall (m+1) p.1 ↔ CenteredPair (bjsEquiv (m+1) p) D U := by
  let tau := complement p.1
  let x := BJSData.ofPerm tau ((complement_avoid p.1).mp p.2)
  have h : x.toPerm = tau := BJSData.toPerm_ofPerm _ _
  rw [centeredPair_iff_valley]
  change strictSmall (m+1) p.1 ↔ ValleyAt (BJSData.dyckEquiv (m+1) x).1.toList (m+1)
  rw [BJSData.upper_coord_antidiagonal (by omega),h]
  constructor
  · rintro ⟨i,hi,hs⟩
    have ht : tau i = i.rev := by simp [tau,complement,hi]
    exact ⟨i,by rwa [ht],ht⟩
  · rintro ⟨i,hi,he⟩
    have hp : p.1 i=i := by
      change (p.1 i).rev=i.rev at he
      exact Fin.rev_injective he
    exact ⟨i,hp,by rwa [he] at hi⟩

theorem small_count_formula : SmallCountFormula := by
  classical
  intro m
  let s := (avoiders (m+1)).filter (strictSmall (m+1))
  have e : ↥s ≃ {p : {p : Equiv.Perm (Fin (m+1)) // avoids123 (m+1) p} //
      strictSmall (m+1) p.1} := by
    refine ⟨fun p => ⟨⟨p.1,(Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2⟩,
      (Finset.mem_filter.mp p.2).2⟩,
      fun p => ⟨p.1.1,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.1.2⟩,p.2⟩⟩,
      fun _ => rfl,fun _ => rfl⟩
  have e' : {p : {p : Equiv.Perm (Fin (m+1)) // avoids123 (m+1) p} // strictSmall (m+1) p.1} ≃ {q : DyckN (m+1) // CenteredPair q D U} :=
    (bjsEquiv (m+1)).subtypeEquiv (fun p => strictSmall_iff_valley p)
  have h := Nat.card_congr (e.trans e')
  rw [midpoint_valley_card] at h
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
  exact h

theorem center_preserves_left {n : ℕ} {p : Equiv.Perm (Fin n)}
    (hp : avoids321 n p) {c : Fin n} (hc : p c=c) {i : Fin n} (hi : i<c) :
    p i<c := by
  classical
  by_contra h
  have hne : p i ≠ c := by
    intro he
    exact ne_of_lt hi (p.injective (he.trans hc.symm))
  have hig : c<p i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
  have hj : ∃ j, c<j ∧ p j<c := by
    by_contra hn
    push Not at hn
    have hsub : (Finset.Iio c).image p.symm ⊆ (Finset.Iio c).erase i := by
      intro k hk
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
      have hxc := Finset.mem_Iio.mp hx
      apply Finset.mem_erase.mpr
      refine ⟨?_,?_⟩
      · intro he
        have he' := congrArg p he
        rw [p.apply_symm_apply] at he'
        exact (not_lt_of_ge (le_of_lt hig)) (he' ▸ hxc)
      · apply Finset.mem_Iio.mpr
        by_contra hkc
        have hge : c ≤ p.symm x := le_of_not_gt hkc
        rcases lt_or_eq_of_le hge with hlt | heq
        · have hh := hn _ hlt
          rw [p.apply_symm_apply] at hh
          exact not_lt_of_ge hh hxc
        · have he := congrArg p heq
          rw [p.apply_symm_apply,hc] at he
          exact ne_of_lt hxc he.symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ p.symm.injective,
      Finset.card_erase_of_mem (Finset.mem_Iio.mpr hi)] at hcard
    have hpos := Finset.card_pos.mpr ⟨i,Finset.mem_Iio.mpr hi⟩
    omega
  obtain ⟨j,hcj,hpj⟩ := hj
  exact hp ⟨i,c,j,hi,hcj,by simpa [hc] using hig,by simpa [hc] using hpj⟩

theorem inverse_avoids321 {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : avoids321 n p) :
    avoids321 n p.symm := by
  rintro ⟨i,j,k,hij,hjk,hpi,hpk⟩
  apply hp
  refine ⟨p.symm k,p.symm j,p.symm i,hpk,hpi,?_,?_⟩
  · simpa using hjk
  · simpa using hij

theorem center_left_iff {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : avoids321 n p)
    {c : Fin n} (hc : p c=c) (i : Fin n) : p i<c ↔ i<c := by
  constructor
  · intro hi
    have hc' : p.symm c=c := (congrArg p.symm hc.symm).trans (p.symm_apply_apply c)
    simpa using center_preserves_left (inverse_avoids321 hp) hc' hi
  · exact center_preserves_left hp hc

theorem center_right_iff {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : avoids321 n p)
    {c : Fin n} (hc : p c=c) (i : Fin n) : c < p i ↔ c < i := by
  have h := center_left_iff hp hc i
  have he : p i=c ↔ i=c := by
    constructor
    · intro hh
      exact p.injective (hh.trans hc.symm)
    · rintro rfl
      exact hc
  constructor <;> intro hh <;> by_contra hn
  · have hle : i ≤ c := le_of_not_gt hn
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact lt_asymm hh (h.mpr hlt)
    · exact ne_of_lt hh (he.mpr heq).symm
  · have hle : p i ≤ c := le_of_not_gt hn
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact lt_asymm hh (h.mp hlt)
    · exact ne_of_lt hh (he.mp heq).symm

def middle (m : ℕ) : Fin (2*m+1) := ⟨m,by omega⟩

def leftIndex {m : ℕ} (i : Fin m) : Fin (2*m+1) :=
  ⟨i.val,by have := i.isLt; omega⟩

def rightIndex {m : ℕ} (i : Fin m) : Fin (2*m+1) :=
  ⟨m+1+i.val,by have := i.isLt; omega⟩

def leftRestriction {m : ℕ} (p : Equiv.Perm (Fin (2*m+1))) (hp : avoids321 (2*m+1) p)
    (hc : p (middle m)=middle m) : Equiv.Perm (Fin m) where
  toFun i := ⟨(p (leftIndex i)).val, (center_left_iff hp hc (leftIndex i)).mpr i.isLt⟩
  invFun i := ⟨(p.symm (leftIndex i)).val, by
    have hi := center_left_iff hp hc (p.symm (leftIndex i))
    rw [p.apply_symm_apply] at hi
    exact hi.mp i.isLt⟩
  left_inv i := by
    apply Fin.ext
    change (p.symm (p (leftIndex i))).val = i.val
    rw [p.symm_apply_apply]
    rfl
  right_inv i := by
    apply Fin.ext
    change (p (p.symm (leftIndex i))).val = i.val
    rw [p.apply_symm_apply]
    rfl

def rightRestriction {m : ℕ} (p : Equiv.Perm (Fin (2*m+1))) (hp : avoids321 (2*m+1) p)
    (hc : p (middle m)=middle m) : Equiv.Perm (Fin m) where
  toFun i := ⟨(p (rightIndex i)).val-(m+1), by
    have h := (p (rightIndex i)).isLt
    have hi := i.isLt
    omega⟩
  invFun i := ⟨(p.symm (rightIndex i)).val-(m+1), by
    have h := (p.symm (rightIndex i)).isLt
    have hi := i.isLt
    omega⟩
  left_inv i := by
    have hgt := (center_right_iff hp hc (rightIndex i)).mpr
      (show (middle m).val < (rightIndex i).val by simp [middle,rightIndex]; omega)
    have heq : rightIndex ⟨(p (rightIndex i)).val-(m+1),by have := (p (rightIndex i)).isLt; have := i.isLt; omega⟩ = p (rightIndex i) := by
      apply Fin.ext
      change m+1+((p (rightIndex i)).val-(m+1)) = (p (rightIndex i)).val
      change m < (p (rightIndex i)).val at hgt
      omega
    apply Fin.ext
    change (p.symm (rightIndex ⟨(p (rightIndex i)).val-(m+1),_⟩)).val-(m+1)=i.val
    rw [heq,p.symm_apply_apply]
    change (m+1+i.val)-(m+1)=i.val
    omega
  right_inv i := by
    have hi := center_right_iff hp hc (p.symm (rightIndex i))
    rw [p.apply_symm_apply] at hi
    have hgt := hi.mp (show (middle m).val < (rightIndex i).val by simp [middle,rightIndex]; omega)
    have heq : rightIndex ⟨(p.symm (rightIndex i)).val-(m+1),by have := (p.symm (rightIndex i)).isLt; have := i.isLt; omega⟩ = p.symm (rightIndex i) := by
      apply Fin.ext
      change m+1+((p.symm (rightIndex i)).val-(m+1)) = (p.symm (rightIndex i)).val
      change m < (p.symm (rightIndex i)).val at hgt
      omega
    apply Fin.ext
    change (p (rightIndex ⟨(p.symm (rightIndex i)).val-(m+1),_⟩)).val-(m+1)=i.val
    rw [heq,p.apply_symm_apply]
    change (m+1+i.val)-(m+1)=i.val
    omega

theorem leftRestriction_avoids {m : ℕ} (p : Equiv.Perm (Fin (2*m+1)))
    (hp : avoids321 (2*m+1) p) (hc : p (middle m)=middle m) :
    avoids321 m (leftRestriction p hp hc) := by
  rintro ⟨i,j,k,hij,hjk,hpi,hpk⟩
  apply hp
  exact ⟨leftIndex i,leftIndex j,leftIndex k,hij,hjk,hpi,hpk⟩

theorem rightRestriction_avoids {m : ℕ} (p : Equiv.Perm (Fin (2*m+1)))
    (hp : avoids321 (2*m+1) p) (hc : p (middle m)=middle m) :
    avoids321 m (rightRestriction p hp hc) := by
  rintro ⟨i,j,k,hij,hjk,hpi,hpk⟩
  apply hp
  refine ⟨rightIndex i,rightIndex j,rightIndex k,?_,?_,?_,?_⟩
  · change m+1+i.val < m+1+j.val
    exact Nat.add_lt_add_left hij _
  · change m+1+j.val < m+1+k.val
    exact Nat.add_lt_add_left hjk _
  · change (p (rightIndex j)).val < (p (rightIndex i)).val
    change (p (rightIndex j)).val-(m+1) < (p (rightIndex i)).val-(m+1) at hpi
    omega
  · change (p (rightIndex k)).val < (p (rightIndex j)).val
    change (p (rightIndex k)).val-(m+1) < (p (rightIndex j)).val-(m+1) at hpk
    omega

theorem restrictions_injective {m : ℕ}
    (p q : Equiv.Perm (Fin (2*m+1))) (hp : avoids321 (2*m+1) p) (hq : avoids321 (2*m+1) q)
    (hpc : p (middle m)=middle m) (hqc : q (middle m)=middle m)
    (hl : leftRestriction p hp hpc=leftRestriction q hq hqc)
    (hr : rightRestriction p hp hpc=rightRestriction q hq hqc) : p=q := by
  ext i
  rcases lt_trichotomy i.val m with hi | hi | hi
  · let j : Fin m := ⟨i.val,hi⟩
    have h := congrArg (fun r : Equiv.Perm (Fin m) => (r j).val) hl
    exact h
  · have he : i=middle m := Fin.ext hi
    rw [he,hpc,hqc]
  · let j : Fin m := ⟨i.val-(m+1),by have := i.isLt; omega⟩
    have he : rightIndex j=i := by apply Fin.ext; change m+1+(i.val-(m+1))=i.val; omega
    have h := congrArg (fun r : Equiv.Perm (Fin m) => (r j).val) hr
    change (p (rightIndex j)).val-(m+1)=(q (rightIndex j)).val-(m+1) at h
    rw [he] at h
    have hp' := (center_right_iff hp hpc i).mpr (show middle m < i from hi)
    have hq' := (center_right_iff hq hqc i).mpr (show middle m < i from hi)
    change m < (p i).val at hp'
    change m < (q i).val at hq'
    omega

def joinFun {m : ℕ} (p q : Equiv.Perm (Fin m)) (i : Fin (2*m+1)) : Fin (2*m+1) :=
  if h : i.val < m then leftIndex (p ⟨i.val,h⟩)
  else if hmid : i.val=m then middle m
  else rightIndex (q ⟨i.val-(m+1),by have := i.isLt; omega⟩)

theorem joinFun_left {m : ℕ} (p q : Equiv.Perm (Fin m)) (i : Fin m) :
    joinFun p q (leftIndex i) = leftIndex (p i) := by
  have h : (leftIndex i).val < m := i.isLt
  simp [joinFun,leftIndex]

theorem joinFun_middle {m : ℕ} (p q : Equiv.Perm (Fin m)) :
    joinFun p q (middle m) = middle m := by simp [joinFun,middle]

theorem joinFun_right {m : ℕ} (p q : Equiv.Perm (Fin m)) (i : Fin m) :
    joinFun p q (rightIndex i) = rightIndex (q i) := by
  have h : ¬ (rightIndex i).val < m := by change ¬m+1+i.val < m; omega
  have hm : (rightIndex i).val ≠ m := by change m+1+i.val≠m; omega
  simp only [joinFun,h,dite_false,hm]
  congr 2
  apply Fin.ext
  change (m+1+i.val)-(m+1)=i.val
  omega

theorem index_trichotomy {m : ℕ} (i : Fin (2*m+1)) :
    (∃ j : Fin m,i=leftIndex j) ∨ i=middle m ∨ (∃ j : Fin m,i=rightIndex j) := by
  rcases lt_trichotomy i.val m with hl | he | hr
  · exact Or.inl ⟨⟨i.val,hl⟩,rfl⟩
  · exact Or.inr (Or.inl (Fin.ext he))
  · let j : Fin m := ⟨i.val-(m+1),by have := i.isLt; omega⟩
    exact Or.inr (Or.inr ⟨j,by apply Fin.ext; change i.val=m+1+(i.val-(m+1)); omega⟩)

def joinPerm {m : ℕ} (p q : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2*m+1)) where
  toFun := joinFun p q
  invFun := joinFun p.symm q.symm
  left_inv i := by
    rcases index_trichotomy i with ⟨j,rfl⟩ | rfl | ⟨j,rfl⟩
    · simp [joinFun_left]
    · simp [joinFun_middle]
    · simp [joinFun_right]
  right_inv i := by
    rcases index_trichotomy i with ⟨j,rfl⟩ | rfl | ⟨j,rfl⟩
    · simp [joinFun_left]
    · simp [joinFun_middle]
    · simp [joinFun_right]

theorem joinPerm_avoids {m : ℕ} {p q : Equiv.Perm (Fin m)}
    (hp : avoids321 m p) (hq : avoids321 m q) : avoids321 (2*m+1) (joinPerm p q) := by
  rintro ⟨i,j,k,hij,hjk,hpi,hpk⟩
  change joinFun p q j < joinFun p q i at hpi
  change joinFun p q k < joinFun p q j at hpk
  rcases index_trichotomy i with ⟨a,rfl⟩ | rfl | ⟨a,rfl⟩ <;>
  rcases index_trichotomy j with ⟨b,rfl⟩ | rfl | ⟨b,rfl⟩ <;>
  rcases index_trichotomy k with ⟨c,rfl⟩ | rfl | ⟨c,rfl⟩ <;>
  simp only [joinFun_left,joinFun_middle,joinFun_right] at hpi hpk
  all_goals first
    | exact hp ⟨a,b,c,hij,hjk,hpi,hpk⟩
    | apply hq
      refine ⟨a,b,c,?_,?_,?_,?_⟩
      all_goals simp only [Fin.lt_def,rightIndex] at *; omega
    | simp only [Fin.lt_def,leftIndex,rightIndex,middle] at *
      omega

theorem central321_count (m : ℕ) :
    Nat.card {p : Equiv.Perm (Fin (2*m+1)) // avoids321 (2*m+1) p ∧ p (middle m)=middle m} =
      catalan m ^ 2 := by
  let α := {p : Equiv.Perm (Fin (2*m+1)) // avoids321 (2*m+1) p ∧ p (middle m)=middle m}
  let β := {p : Equiv.Perm (Fin m) // avoids321 m p}
  let f (p : α) : β × β :=
    (⟨leftRestriction p.1 p.2.1 p.2.2,leftRestriction_avoids p.1 p.2.1 p.2.2⟩,
     ⟨rightRestriction p.1 p.2.1 p.2.2,rightRestriction_avoids p.1 p.2.1 p.2.2⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      apply Subtype.ext
      exact restrictions_injective p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2
        (congrArg (fun v : β × β => v.1.1) h) (congrArg (fun v : β × β => v.2.1) h)
    · intro pair
      let p := joinPerm pair.1.1 pair.2.1
      have hp := joinPerm_avoids pair.1.2 pair.2.2
      have hc : p (middle m)=middle m := joinFun_middle pair.1.1 pair.2.1
      refine ⟨⟨p,hp,hc⟩,?_⟩
      apply Prod.ext
      · apply Subtype.ext
        ext i
        change (joinFun pair.1.1 pair.2.1 (leftIndex i)).val = (pair.1.1 i).val
        rw [joinFun_left]
        rfl
      · apply Subtype.ext
        ext i
        change (joinFun pair.1.1 pair.2.1 (rightIndex i)).val-(m+1) = (pair.2.1 i).val
        rw [joinFun_right]
        change m+1+(pair.2.1 i).val-(m+1) = (pair.2.1 i).val
        omega
  have eβ : β ≃ DyckN m := (BJSData.permEquiv m).trans (BJSData.dyckEquiv m)
  have e : α ≃ DyckN m × DyckN m := (Equiv.ofBijective f hf).trans (Equiv.prodCongr eβ eβ)
  rw [Nat.card_congr e]
  simp [Nat.card_eq_fintype_card,dyckN_card,sq]

end Pantone
