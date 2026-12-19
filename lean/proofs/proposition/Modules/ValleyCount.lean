import Modules.WindowInvariant

open DyckStep

namespace Pantone

theorem valleyAt_lt_length {w : List DyckStep} {t : ℕ} (h : ValleyAt w t) :
    t < w.length := (List.getElem?_eq_some_iff.mp h.2.2).choose

theorem valleyAt_append_left (l r : List DyckStep) (t : ℕ) (ht : t < l.length) :
    ValleyAt (l++r) t ↔ ValleyAt l t := by
  unfold ValleyAt
  rw [List.getElem?_append_left (by omega : t-1<l.length), List.getElem?_append_left ht]

theorem valleyAt_append_right (l r : List DyckStep) (t : ℕ) (ht : l.length < t) :
    ValleyAt (l++r) t ↔ ValleyAt r (t-l.length) := by
  unfold ValleyAt
  rw [List.getElem?_append_right (by omega : l.length≤t-1),
    List.getElem?_append_right (by omega : l.length≤t),
    show t-1-l.length=t-l.length-1 by omega]
  exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

theorem valleyAt_append_boundary (l r : List DyckStep) :
    ValleyAt (l++r) l.length ↔ l.getLast? = some D ∧ r.head? = some U := by
  cases l with
  | nil => simp [ValleyAt]
  | cons a l =>
    unfold ValleyAt
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl,
      Nat.sub_self, ← List.head?_eq_getElem?, ← List.getLast?_eq_getElem?]
    simp

noncomputable def boundaryValley (l r : List DyckStep) : ℕ := by
  classical
  exact if l.getLast? = some D ∧ r.head? = some U then 1 else 0

theorem valleyTimes_append_card (l r : List DyckStep) :
    (valleyTimes (l++r)).card =
      (valleyTimes l).card + (valleyTimes r).card + boundaryValley l r := by
  classical
  let emb : ℕ ↪ ℕ := ⟨fun i => l.length+i, by intro i j h; change l.length+i=l.length+j at h; omega⟩
  let mid : Finset ℕ := if l.getLast? = some D ∧ r.head? = some U
    then {l.length} else ∅
  have hmemmid (t : ℕ) : t ∈ mid ↔ t = l.length ∧
      l.getLast? = some D ∧ r.head? = some U := by
    by_cases h : l.getLast? = some D ∧ r.head? = some U <;> simp [mid,h]
  have he : valleyTimes (l++r) =
      (valleyTimes l ∪ (valleyTimes r).map emb) ∪ mid := by
    ext t
    simp only [Finset.mem_union, mem_valleyTimes, Finset.mem_map, hmemmid]
    rcases lt_trichotomy t l.length with h | h | h
    · rw [valleyAt_append_left l r t h]
      constructor
      · exact fun hv => Or.inl (Or.inl hv)
      · rintro ((hv | ⟨s,_,hs⟩) | ⟨hs,_⟩)
        · exact hv
        · change l.length+s=t at hs
          omega
        · omega
    · subst t
      rw [valleyAt_append_boundary]
      constructor
      · exact fun hv => Or.inr ⟨rfl,hv⟩
      · rintro ((hv | ⟨s,hs,hse⟩) | ⟨_,hv⟩)
        · have := valleyAt_lt_length hv
          omega
        · change l.length+s=l.length at hse
          have hz : s=0 := by omega
          exact (False.elim (by have hpos := hs.1; omega))
        · exact hv
    · rw [valleyAt_append_right l r t h]
      constructor
      · intro hv
        refine Or.inl (Or.inr ⟨t-l.length,hv,?_⟩)
        change l.length+(t-l.length)=t
        omega
      · rintro ((hv | ⟨s,hs,hse⟩) | ⟨hs,_⟩)
        · have := valleyAt_lt_length hv
          omega
        · change l.length+s=t at hse
          have heq : t-l.length=s := by omega
          rwa [heq]
        · omega
  have hdis : Disjoint (valleyTimes l) ((valleyTimes r).map emb) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    have h := valleyAt_lt_length (mem_valleyTimes.mp ht)
    obtain ⟨s,_,hs⟩ := Finset.mem_map.mp ht'
    change l.length+s=t at hs
    omega
  have hmid : Disjoint (valleyTimes l ∪ (valleyTimes r).map emb) mid := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    have h := (hmemmid t).mp ht'
    rcases Finset.mem_union.mp ht with hv | hv
    · have := valleyAt_lt_length (mem_valleyTimes.mp hv)
      omega
    · obtain ⟨s,hs,hse⟩ := Finset.mem_map.mp hv
      change l.length+s=t at hse
      have hs' := (mem_valleyTimes.mp hs).1
      omega
  rw [he, Finset.card_union_of_disjoint hmid, Finset.card_union_of_disjoint hdis,
    Finset.card_map]
  congr 1
  by_cases h : l.getLast? = some D ∧ r.head? = some U <;> simp [mid,boundaryValley,h]

theorem valley_card_replace_extended (l e e' r : List DyckStep)
    (hfirst : e.head? = e'.head?) (hlast : e.getLast? = e'.getLast?)
    (hne' : e' ≠ [])
    (hc : (valleyTimes e).card = (valleyTimes e').card) :
    (valleyTimes (l++e++r)).card = (valleyTimes (l++e'++r)).card := by
  rw [valleyTimes_append_card (l++e) r, valleyTimes_append_card (l++e') r,
    valleyTimes_append_card l e, valleyTimes_append_card l e', hc]
  have hb : boundaryValley l e = boundaryValley l e' := by
    simp [boundaryValley,hfirst]
  have hb' : boundaryValley (l++e) r = boundaryValley (l++e') r := by
    simp [boundaryValley,List.getLast?_append,List.getLast?_eq_none_iff,hne',hlast]
  rw [hb,hb']

end Pantone

namespace Pantone

theorem window_card_of_extended (l z z' r : List DyckStep) (a b : DyckStep)
    (hc : (valleyTimes (a::z++[b])).card = (valleyTimes (a::z'++[b])).card) :
    (valleyTimes ((l++[a])++z++(b::r))).card =
      (valleyTimes ((l++[a])++z'++(b::r))).card := by
  have h : (valleyTimes (l++(a::z++[b])++r)).card =
      (valleyTimes (l++(a::z'++[b])++r)).card := by
    apply valley_card_replace_extended
    · rfl
    · change (([a]++z)++[b]).getLast? = (([a]++z')++[b]).getLast?
      rw [List.getLast?_append (l := [a]++z) (l' := [b]), List.getLast?_append (l := [a]++z') (l' := [b])]
      rfl
    · simp
    · exact hc
  simpa [List.append_assoc] using h

theorem window_extended_anti_invariant {n : ℕ} (hn : 0<n) (x y : BJSData n)
    (l z z' r : List DyckStep) (a b : DyckStep)
    (hx : (BJSData.dyckEquiv n x).1.toList = (l++[a])++z++(b::r))
    (hy : (BJSData.dyckEquiv n y).1.toList = (l++[a])++z'++(b::r))
    (hp : (l++[a]).length = n-1)
    (hu : z.count U = z'.count U) (hd : z.count D = z'.count D)
    (hh : (l++[a]).count D + 2*z.length + 3 ≤ (l++[a]).count U)
    (hc : (valleyTimes (a::z++[b])).card = (valleyTimes (a::z'++[b])).card)
    (i : Fin n) (hi : i.rev ≤ i) :
    x.toPerm i = i.rev ↔ y.toPerm i = i.rev :=
  window_lowerAnti_invariant hn x y (l++[a]) z z' (b::r)
    hx hy hp hu hd hh (window_card_of_extended l z z' r a b hc) i hi


end Pantone
