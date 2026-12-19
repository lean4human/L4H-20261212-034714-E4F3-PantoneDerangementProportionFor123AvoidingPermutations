import Modules.WindowScale
import Modules.FirstMomentFinal

open Filter
open scoped Topology Classical

namespace Pantone

abbrev AvoidSubtype (n : ℕ) := {p : Equiv.Perm (Fin n) // avoids123 n p}

def lowerFixed (n : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ i : Fin n, p i=i ∧ i.rev ≤ i

theorem lowerFixed_split {n : ℕ} (p : Equiv.Perm (Fin n)) :
    lowerFixed n p ↔ strictLarge n p ∨ central n p := by
  constructor
  · rintro ⟨i,hi,hle⟩
    rcases lt_or_eq_of_le hle with hl|hl
    · exact Or.inl ⟨i,hi,hl⟩
    · exact Or.inr ⟨i,hi,hl.symm⟩
  · rintro (⟨i,hi,hl⟩|⟨i,hi,hl⟩)
    · exact ⟨i,hi,hl.le⟩
    · exact ⟨i,hi,hl.symm.le⟩

theorem large_central_disjoint {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : avoids123 n p) :
    ¬(strictLarge n p ∧ central n p) := by
  rintro ⟨⟨i,hi,his⟩,⟨j,hj,hjs⟩⟩
  have h := large_fixed_unique hp hi hj his.le hjs.symm.le
  subst j
  rw [←hjs] at his
  exact (lt_irrefl _ his).elim

theorem twoFixed_iff_events {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : avoids123 n p) :
    (fixedPoints p).card=2 ↔ strictSmall n p ∧ lowerFixed n p := by
  rw [lowerFixed_split]
  have h := one_fixed_each p hp
  have hd := large_central_disjoint p hp
  by_cases hs : strictSmall n p <;> by_cases hl : strictLarge n p <;>
    by_cases hc : central n p <;> simp_all <;> exact_mod_cast h

theorem lowerEvent_transport {n : ℕ} (p : AvoidSubtype n) :
    LowerEvent (bjsEquiv n p) ↔ lowerFixed n p.1 := by
  let τ := complement p.1
  let x := BJSData.ofPerm τ ((complement_avoid p.1).mp p.2)
  have h : x.toPerm=τ := BJSData.toPerm_ofPerm _ _
  unfold LowerEvent lowerFixed
  change (∃ i : Fin n, i.rev ≤ i ∧
    ((BJSData.dyckEquiv n).symm (BJSData.dyckEquiv n x)).toPerm i=i.rev) ↔ _
  rw [Equiv.symm_apply_apply,h]
  constructor
  · rintro ⟨i,hi,he⟩
    change (p.1 i).rev=i.rev at he
    exact ⟨i,Fin.rev_injective he,hi⟩
  · rintro ⟨i,hi,hr⟩
    exact ⟨i,hr,by simp [τ,complement,hi]⟩

theorem upperEvent_transport {m : ℕ} (p : AvoidSubtype (m+1)) :
    UpperEvent (bjsEquiv (m+1) p) ↔ strictSmall (m+1) p.1 := by
  exact (centeredPair_iff_valley (bjsEquiv (m+1) p)).symm.trans (strictSmall_iff_valley p).symm

theorem avoid_filter_card (n : ℕ) (P : Equiv.Perm (Fin n)→Prop) :
    Nat.card {p : AvoidSubtype n // P p.1} = ((avoiders n).filter P).card := by
  let e : {p : AvoidSubtype n // P p.1} ≃ ↥((avoiders n).filter P) := {
    toFun := fun p => ⟨p.1.1,by simp [avoiders,p.1.2,p.2]⟩
    invFun := fun p => ⟨⟨p.1,(Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2⟩,
      (Finset.mem_filter.mp p.2).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem lower_count_exact (m : ℕ) :
    ((avoiders (m+1)).filter (lowerFixed (m+1))).card=catalan m := by
  classical
  have he : (avoiders (m+1)).filter (lowerFixed (m+1)) =
      (avoiders (m+1)).filter (strictLarge (m+1)) ∪
        (avoiders (m+1)).filter (central (m+1)) := by
    ext p
    simp [lowerFixed_split]
    tauto
  have hd : Disjoint ((avoiders (m+1)).filter (strictLarge (m+1)))
      ((avoiders (m+1)).filter (central (m+1))) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have havo := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    exact large_central_disjoint p havo ⟨hp',hq'⟩
  rw [he,Finset.card_union_of_disjoint hd]
  change largeCount (m+1)+centralCount (m+1)=_
  rw [←smallCount_eq_largeCount,small_count_formula,central_count_formula]
  have hi := correction_le_catalan m
  omega

theorem lower_prob_exact (m : ℕ) :
    finiteProb (fun w : DyckN (m+1) => LowerEvent w) =
      (catalan m:ℝ)/catalan (m+1) := by
  let e := (bjsEquiv (m+1)).subtypeEquiv
    (p:=fun p => lowerFixed (m+1) p.1) (q:=LowerEvent)
    (fun p => (lowerEvent_transport p).symm)
  unfold finiteProb
  rw [←Nat.card_congr e,avoid_filter_card,lower_count_exact,dyck_card_catalan]

theorem lower_prob_limit :
    Tendsto (fun n => finiteProb (fun w : DyckN n => LowerEvent w)) atTop (nhds (1/4:ℝ)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [lower_prob_exact] using catalan_ratio_limit

theorem joint_prob_exact (m : ℕ) :
    finiteProb (fun w : DyckN (m+1) => UpperEvent w ∧ LowerEvent w) =
      ((twoFixedAvoiders (m+1)).card:ℝ)/((avoiders (m+1)).card:ℝ) := by
  let e := (bjsEquiv (m+1)).subtypeEquiv
    (p:=fun p => (fixedPoints p.1).card=2)
    (q:=fun w => UpperEvent w ∧ LowerEvent w)
    (fun p => by rw [upperEvent_transport p,lowerEvent_transport p,twoFixed_iff_events p.1 p.2])
  unfold finiteProb
  rw [←Nat.card_congr e,avoid_filter_card (m+1) (fun p => (fixedPoints p).card=2),dyck_card_catalan,catalan_count]
  congr 3
  unfold twoFixedAvoiders
  ext p
  simp

theorem two_fixed_limit :
    Tendsto (fun n => ((twoFixedAvoiders n).card:ℝ)/((avoiders n).card:ℝ))
      atTop (nhds (1/16:ℝ)) := by
  have h := dyck_moment_difference_limit.add ((tendsto_const_nhds (x:=(1/4:ℝ))).mul lower_prob_limit)
  have hj : Tendsto (fun n => finiteProb (fun w : DyckN n => UpperEvent w ∧ LowerEvent w))
      atTop (nhds (1/16:ℝ)) := by
    convert h using 1
    · ext n
      ring
    · norm_num
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hh := (tendsto_add_atTop_iff_nat 1).mpr hj
  simpa only [joint_prob_exact] using hh

end Pantone
