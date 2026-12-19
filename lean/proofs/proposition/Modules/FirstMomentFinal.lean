import Modules.FirstMomentTransport

open Filter
open scoped Topology

namespace Pantone


theorem central_even_iff {m : ℕ} (p : Equiv.Perm (Fin (2*m+1))) :
    central (2*m+1) p ↔ p (middle m)=middle m := by
  constructor
  · rintro ⟨i,hi,hrev⟩
    have hv := congrArg Fin.val hrev
    rw [Fin.val_rev] at hv
    have hmid : i=middle m := by apply Fin.ext; change i.val=m; have := i.isLt; omega
    rwa [hmid] at hi
  · intro h
    refine ⟨middle m,h,?_⟩
    apply Fin.ext
    rw [Fin.val_rev]
    change m=2*m+1-(m+1)
    omega



theorem central_count_formula : CentralCountFormula := by
  classical
  intro m
  by_cases hm : m%2=0
  · obtain ⟨k,rfl⟩ : ∃ k,m=2*k := ⟨m/2,by omega⟩
    let s := (avoiders (2*k+1)).filter (central (2*k+1))
    have e : ↥s ≃ {p : {p : Equiv.Perm (Fin (2*k+1)) // avoids123 (2*k+1) p} // central (2*k+1) p.1} :=
      ⟨fun p => ⟨⟨p.1,(Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2⟩,
        (Finset.mem_filter.mp p.2).2⟩,
        fun p => ⟨p.1.1,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.1.2⟩,p.2⟩⟩,
        fun _ => rfl,fun _ => rfl⟩
    have e' : {p : {p : Equiv.Perm (Fin (2*k+1)) // avoids123 (2*k+1) p} // central (2*k+1) p.1} ≃
        {p : {p : Equiv.Perm (Fin (2*k+1)) // avoids321 (2*k+1) p} // p.1 (middle k)=middle k} :=
      (complementEquiv (2*k+1)).subtypeEquiv (by
        intro p
        rw [central_even_iff]
        have hrev : (middle k).rev=middle k := by
          apply Fin.ext
          rw [Fin.val_rev]
          change 2*k+1-(k+1)=k
          omega
        change p.1 (middle k)=middle k ↔ (p.1 (middle k)).rev=middle k
        constructor
        · intro h
          exact (congrArg Fin.rev h).trans hrev
        · intro h
          exact Fin.rev_injective (h.trans hrev.symm))
    have e'' :
        {p : {p : Equiv.Perm (Fin (2*k+1)) // avoids321 (2*k+1) p} // p.1 (middle k)=middle k} ≃
        {p : Equiv.Perm (Fin (2*k+1)) // avoids321 (2*k+1) p ∧ p (middle k)=middle k} :=
      ⟨fun p => ⟨p.1.1,p.1.2,p.2⟩,fun p => ⟨⟨p.1,p.2.1⟩,p.2.2⟩,
        fun _ => rfl,fun _ => rfl⟩
    have h := Nat.card_congr (e.trans (e'.trans e''))
    rw [central321_count,Nat.card_eq_fintype_card,Fintype.card_coe] at h
    change s.card = _
    simpa using h
  · have hzero : centralCount (m+1)=0 := by
      unfold centralCount
      rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      intro p hp
      rintro ⟨i,hi,hrev⟩
      have hv := congrArg Fin.val hrev
      rw [Fin.val_rev] at hv
      have hi' := i.isLt
      omega
    simp [hm,hzero]



theorem correction_le_catalan (m : ℕ) :
    (if m%2=0 then catalan (m/2)^2 else 0) ≤ catalan m := by
  classical
  rw [←midpoint_balanced_card]
  have h := Fintype.card_le_of_injective
    (fun p : {p : DyckN m // MidpointBalanced p} => p.1) Subtype.val_injective
  simpa [Nat.card_eq_fintype_card,dyckN_card] using h

theorem first_moment_exact : FirstMomentCount :=
  firstMoment_of_small_central small_count_formula central_count_formula correction_le_catalan

theorem mean_limit :
    Tendsto (fun n => totalFixed n / ((avoiders n).card : ℝ))
      atTop (nhds (1/2 : ℝ)) :=
  mean_limit_of_counts catalan_count first_moment_exact

end Pantone
