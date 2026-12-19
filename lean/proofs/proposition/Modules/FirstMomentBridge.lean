import Modules.BJS
import Modules.CatalanLimits
import Modules.MidpointDyck

open Filter
open scoped BigOperators Topology

namespace Pantone

def complement {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  p.trans Fin.revPerm

theorem complement_avoid {n : ℕ} (p : Equiv.Perm (Fin n)) :
    avoids123 n p ↔ avoids321 n (complement p) := by
  constructor
  · rintro h ⟨i,j,k,hij,hjk,hpi,hpk⟩
    apply h
    change (p j).rev < (p i).rev at hpi
    change (p k).rev < (p j).rev at hpk
    exact ⟨i,j,k,hij,hjk,Fin.rev_lt_rev.mp hpi,Fin.rev_lt_rev.mp hpk⟩
  · rintro h ⟨i,j,k,hij,hjk,hpi,hpk⟩
    exact h ⟨i,j,k,hij,hjk,Fin.rev_lt_rev.mpr hpi,Fin.rev_lt_rev.mpr hpk⟩

theorem small_fixed_unique {n : ℕ} {p : Equiv.Perm (Fin n)} (h : avoids123 n p)
    {i j : Fin n} (hi : p i = i) (hj : p j = j)
    (his : i < i.rev) (hjs : j < j.rev) : i = j := by
  have havo := (complement_avoid p).mp h
  have hci : complement p i = i.rev := by simp [complement,hi]
  have hcj : complement p j = j.rev := by simp [complement,hj]
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hinc := excedances_increasing havo hlt (hci ▸ his) (hcj ▸ hjs)
    rw [hci,hcj] at hinc
    exact lt_asymm hinc (Fin.rev_lt_rev.mpr hlt)
  · have hinc := excedances_increasing havo hgt (hcj ▸ hjs) (hci ▸ his)
    rw [hci,hcj] at hinc
    exact lt_asymm hinc (Fin.rev_lt_rev.mpr hgt)

theorem large_fixed_unique {n : ℕ} {p : Equiv.Perm (Fin n)} (h : avoids123 n p)
    {i j : Fin n} (hi : p i = i) (hj : p j = j)
    (his : i.rev ≤ i) (hjs : j.rev ≤ j) : i = j := by
  have havo := (complement_avoid p).mp h
  have hci : complement p i = i.rev := by simp [complement,hi]
  have hcj : complement p j = j.rev := by simp [complement,hj]
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hinc := nonexcedances_increasing havo hlt (hci ▸ his) (hcj ▸ hjs)
    rw [hci,hcj] at hinc
    exact lt_asymm hinc (Fin.rev_lt_rev.mpr hlt)
  · have hinc := nonexcedances_increasing havo hgt (hcj ▸ hjs) (hci ▸ his)
    rw [hci,hcj] at hinc
    exact lt_asymm hinc (Fin.rev_lt_rev.mpr hgt)

def strictSmall (n : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ i : Fin n, p i = i ∧ i < i.rev

def strictLarge (n : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ i : Fin n, p i = i ∧ i.rev < i

def central (n : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ i : Fin n, p i = i ∧ i = i.rev

noncomputable def smallCount (n : ℕ) : ℕ := by
  classical
  exact ((avoiders n).filter (strictSmall n)).card

noncomputable def largeCount (n : ℕ) : ℕ := by
  classical
  exact ((avoiders n).filter (strictLarge n)).card

noncomputable def centralCount (n : ℕ) : ℕ := by
  classical
  exact ((avoiders n).filter (central n)).card

open Classical in
theorem one_fixed_each {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : avoids123 n p) :
    ((fixedPoints p).card : ℝ) =
      (if strictSmall n p then 1 else 0) +
      (if strictLarge n p then 1 else 0) +
      (if central n p then 1 else 0) := by
  classical
  let s := (fixedPoints p).filter (fun i => i < i.rev)
  let l := (fixedPoints p).filter (fun i => i.rev < i)
  let c := (fixedPoints p).filter (fun i => i = i.rev)
  have hs : s.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    exact small_fixed_unique hp (Finset.mem_filter.mp hi'.1).2 (Finset.mem_filter.mp hj'.1).2 hi'.2 hj'.2
  have hl : l.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    exact large_fixed_unique hp (Finset.mem_filter.mp hi'.1).2 (Finset.mem_filter.mp hj'.1).2 (le_of_lt hi'.2) (le_of_lt hj'.2)
  have hc : c.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    exact large_fixed_unique hp (Finset.mem_filter.mp hi'.1).2 (Finset.mem_filter.mp hj'.1).2 (le_of_eq hi'.2.symm) (le_of_eq hj'.2.symm)
  have hsl : Disjoint s l := Finset.disjoint_left.mpr (by
    intro i hi hj
    exact lt_asymm (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have hsc : Disjoint s c := Finset.disjoint_left.mpr (by
    intro i hi hj
    exact ne_of_lt (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have hlc : Disjoint l c := Finset.disjoint_left.mpr (by
    intro i hi hj
    exact ne_of_lt (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2.symm)
  have hsum : s.card + l.card + c.card = (fixedPoints p).card := by
    have hslc : Disjoint (s ∪ l) c := Finset.disjoint_left.mpr (by
      intro i hi hci
      rcases Finset.mem_union.mp hi with hi' | hi'
      · exact (Finset.disjoint_left.mp hsc) hi' hci
      · exact (Finset.disjoint_left.mp hlc) hi' hci)
    rw [← Finset.card_union_of_disjoint hsl, ← Finset.card_union_of_disjoint hslc]
    congr 1
    ext i
    simp only [s,l,c,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) <;> exact h
    · intro h
      rcases lt_trichotomy i i.rev with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h,hlt⟩)
      · exact Or.inr ⟨h,heq⟩
      · exact Or.inl (Or.inr ⟨h,hgt⟩)
  have count_one (t : Finset (Fin n)) (h : t.card ≤ 1) :
      (t.card : ℝ) = if t.Nonempty then 1 else 0 := by
    split
    · rename_i hne
      have hpos := Finset.card_pos.mpr hne
      have he : t.card = 1 := by omega
      simp [he]
    · rename_i hempty
      have he : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
      simp [he]
  have hs' : s.Nonempty ↔ strictSmall n p := by simp [s,strictSmall,Finset.Nonempty,fixedPoints]
  have hl' : l.Nonempty ↔ strictLarge n p := by simp [l,strictLarge,Finset.Nonempty,fixedPoints]
  have hc' : c.Nonempty ↔ central n p := by simp [c,central,Finset.Nonempty,fixedPoints]
  have ht : (s.card : ℝ) + l.card + c.card = (fixedPoints p).card := by exact_mod_cast hsum
  rw [count_one s hs,count_one l hl,count_one c hc] at ht
  simpa only [hs',hl',hc'] using ht.symm

theorem totalFixed_split (n : ℕ) :
    totalFixed n = (smallCount n : ℝ) + largeCount n + centralCount n := by
  classical
  have h := Finset.sum_congr (rfl : avoiders n = avoiders n) (fun p hp =>
    one_fixed_each p ((Finset.mem_filter.mp hp).2))
  simp only [Finset.sum_add_distrib] at h
  simpa [totalFixed,smallCount,largeCount,centralCount,Finset.sum_ite,
    Finset.sum_const,nsmul_eq_mul] using h

def reverseComplement {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans (p.trans Fin.revPerm)

theorem reverseComplement_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    reverseComplement p i = (p i.rev).rev := rfl

theorem reverseComplement_involutive {n : ℕ} :
    Function.Involutive (reverseComplement (n := n)) := by
  intro p
  ext i
  simp [reverseComplement_apply]

theorem reverseComplement_avoids {n : ℕ} {p : Equiv.Perm (Fin n)} (h : avoids123 n p) :
    avoids123 n (reverseComplement p) := by
  rintro ⟨i,j,k,hij,hjk,hpi,hpj⟩
  apply h
  refine ⟨k.rev,j.rev,i.rev,Fin.rev_lt_rev.mpr hjk,Fin.rev_lt_rev.mpr hij,?_,?_⟩
  · exact Fin.rev_lt_rev.mp hpj
  · exact Fin.rev_lt_rev.mp hpi

theorem reverseComplement_small {n : ℕ} {p : Equiv.Perm (Fin n)} (h : strictSmall n p) :
    strictLarge n (reverseComplement p) := by
  obtain ⟨i,hi,hs⟩ := h
  exact ⟨i.rev,by simp [reverseComplement_apply,hi],by simpa using hs⟩

theorem reverseComplement_large {n : ℕ} {p : Equiv.Perm (Fin n)} (h : strictLarge n p) :
    strictSmall n (reverseComplement p) := by
  obtain ⟨i,hi,hs⟩ := h
  exact ⟨i.rev,by simp [reverseComplement_apply,hi],by simpa using hs⟩

theorem smallCount_eq_largeCount (n : ℕ) : smallCount n = largeCount n := by
  classical
  unfold smallCount largeCount
  apply Finset.card_bij (fun p _ => reverseComplement p)
  · intro p hp
    have h := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,reverseComplement_avoids (Finset.mem_filter.mp h.1).2⟩,
      reverseComplement_small h.2⟩
  · intro p _ q _ hpq
    exact reverseComplement_involutive.injective hpq
  · intro p hp
    have h := Finset.mem_filter.mp hp
    refine ⟨reverseComplement p, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,reverseComplement_avoids (Finset.mem_filter.mp h.1).2⟩,
      reverseComplement_large h.2⟩, reverseComplement_involutive p⟩

theorem totalFixed_small_central (n : ℕ) :
    totalFixed n = 2*(smallCount n : ℝ) + centralCount n := by
  rw [totalFixed_split,←smallCount_eq_largeCount]
  ring

def SmallCountFormula : Prop :=
  ∀ m : ℕ, smallCount (m+1) =
    catalan m - if m % 2 = 0 then catalan (m/2)^2 else 0

def CentralCountFormula : Prop :=
  ∀ m : ℕ, centralCount (m+1) =
    if m % 2 = 0 then catalan (m/2)^2 else 0

theorem firstMoment_of_small_central (hs : SmallCountFormula) (hc : CentralCountFormula)
    (hle : ∀ m, (if m % 2 = 0 then catalan (m/2)^2 else 0) ≤ catalan m) :
    FirstMomentCount := by
  intro m
  rw [totalFixed_small_central,hs,hc]
  split <;> rename_i hm
  · have hh := hle m
    simp [hm] at hh
    rw [Nat.cast_sub hh]
    push_cast
    ring
  · simp

end Pantone
