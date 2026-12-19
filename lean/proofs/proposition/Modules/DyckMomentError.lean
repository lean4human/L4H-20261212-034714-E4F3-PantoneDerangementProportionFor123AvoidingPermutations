import Modules.WindowFiber

open scoped Classical

namespace Pantone

theorem keyFiber_card_filter {n L : ℕ} (k : WindowKey) (P : DyckN n→Prop) :
    Nat.card {q : KeyFiber n L k // P q.1} =
      ((Finset.univ.filter P).filter (fun q : DyckN n => makeWindowKey L q=k)).card := by
  let s := (Finset.univ.filter P).filter (fun q : DyckN n => makeWindowKey L q=k)
  let e : {q : KeyFiber n L k // P q.1} ≃ ↥s := {
    toFun := fun q => ⟨q.1.1,by simp [s,q.1.2,q.2]⟩
    invFun := fun q => ⟨⟨q.1,(Finset.mem_filter.mp q.2).2⟩,
      (Finset.mem_filter.mp (Finset.mem_filter.mp q.2).1).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem keyFiber_card_all {n L : ℕ} (k : WindowKey) :
    Nat.card (KeyFiber n L k) =
      (Finset.univ.filter (fun q : DyckN n => makeWindowKey L q=k)).card := by
  let e : KeyFiber n L k ≃ ↥(Finset.univ.filter (fun q : DyckN n => makeWindowKey L q=k)) :=
    Equiv.subtypeEquivRight (by intro w; simp)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem goodFiber_joint_error {n L : ℕ} (k : WindowKey) (A : ℝ)
    (hn : 2≤n) (hL : L≤n) (hA : 16≤A) (hLA : (L:ℝ)=A^4)
    (w : KeyFiber n L k) (hg : GoodWindowKey A L k) :
    |(Nat.card {q : KeyFiber n L k // UpperEvent q.1 ∧ LowerEvent q.1}:ℝ)-
      (1/4)*(Nat.card {q : KeyFiber n L k // LowerEvent q.1}:ℝ)|≤
      (16/A)*(Nat.card (KeyFiber n L k):ℝ) := by
  have hh := goodWindow_high A L k hg
  by_cases hw : LowerEvent w.1
  · have hc (q : KeyFiber n L k) : LowerEvent q.1 :=
      (lowerEvent_const k hn hL w q hh).mp hw
    let e₁ : {q : KeyFiber n L k // UpperEvent q.1 ∧ LowerEvent q.1} ≃
        {q : KeyFiber n L k // UpperEvent q.1} :=
      Equiv.subtypeEquivRight (by intro q; simp [hc q])
    let e₂ : {q : KeyFiber n L k // LowerEvent q.1} ≃ KeyFiber n L k := {
      toFun := Subtype.val
      invFun := fun q => ⟨q,hc q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    rw [Nat.card_congr e₁,Nat.card_congr e₂]
    let N : ℝ := Nat.card (KeyFiber n L k)
    have hN : 0<N := by
      have : Nonempty (KeyFiber n L k) := ⟨w⟩
      dsimp [N]
      exact_mod_cast (Nat.card_pos (α:=KeyFiber n L k))
    have hr := goodFiber_ratio k A hn hL hA hLA w hg
    change |(Nat.card {q : KeyFiber n L k // UpperEvent q.1}:ℝ)/N-1/4|≤16/A at hr
    have he : |(Nat.card {q : KeyFiber n L k // UpperEvent q.1}:ℝ)-(1/4)*N| =
        |(Nat.card {q : KeyFiber n L k // UpperEvent q.1}:ℝ)/N-1/4| * N := by
      have h : (Nat.card {q : KeyFiber n L k // UpperEvent q.1}:ℝ)-(1/4)*N =
        ((Nat.card {q : KeyFiber n L k // UpperEvent q.1}:ℝ)/N-1/4)*N := by
        field_simp
      rw [h,abs_mul,abs_of_pos hN]
    change |(Nat.card {q : KeyFiber n L k // UpperEvent q.1}:ℝ)-(1/4)*N|≤(16/A)*N
    rw [he]
    exact mul_le_mul_of_nonneg_right hr hN.le
  · have hc (q : KeyFiber n L k) : ¬LowerEvent q.1 :=
      fun h => hw ((lowerEvent_const k hn hL w q hh).mpr h)
    have : IsEmpty {q : KeyFiber n L k // UpperEvent q.1 ∧ LowerEvent q.1} :=
      ⟨fun q => hc q.1 q.2.2⟩
    have : IsEmpty {q : KeyFiber n L k // LowerEvent q.1} := ⟨fun q => hc q.1 q.2⟩
    rw [Nat.card_of_isEmpty,Nat.card_of_isEmpty,Nat.cast_zero]
    simp
    positivity

theorem dyck_card_catalan (n : ℕ) : Nat.card (DyckN n)=catalan n := by
  rw [Nat.card_eq_fintype_card,dyckN_card]

end Pantone

namespace Pantone

theorem dyck_moment_fiber_bound (n L : ℕ) (A : ℝ) (hn : 4≤n) (hL : L≤n)
    (hA : 16≤A) (hLA : (L:ℝ)=A^4) :
    |finiteProb (fun w : DyckN n => UpperEvent w ∧ LowerEvent w)-
      (1/4)*finiteProb (fun w : DyckN n => LowerEvent w)|≤
      16/A+finiteProb (fun w : DyckN n => ¬GoodWindowKey A L (makeWindowKey L w)) := by
  classical
  let P := fun w : DyckN n => UpperEvent w ∧ LowerEvent w
  let Q := fun w : DyckN n => LowerEvent w
  let G := GoodWindowKey A L
  let key := makeWindowKey (n:=n) L
  let : DecidablePred P := Classical.decPred P
  let : DecidablePred Q := Classical.decPred Q
  let : DecidablePred G := Classical.decPred G
  have hA0 : 0<A := by linarith
  have hb := card_fiber_error (Finset.univ : Finset (DyckN n)) key P Q G (16/A) (1/4)
    (by positivity) (by norm_num) (by norm_num) (by
      intro k hk hg
      obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hk
      let wf : KeyFiber n L k := ⟨w,hw⟩
      have h := goodFiber_joint_error k A (by omega) hL hA hLA wf hg
      rw [keyFiber_card_filter k P,keyFiber_card_filter k Q,keyFiber_card_all] at h
      exact h)
  let C : ℝ := Fintype.card (DyckN n)
  have hC : 0<C := by
    dsimp [C]
    rw [dyckN_card]
    exact_mod_cast catalan_pos' n
  change |finiteProb P-(1/4)*finiteProb Q|≤16/A+finiteProb (fun w => ¬G (key w))
  rw [finiteProb_filter,finiteProb_filter,finiteProb_filter]
  change |((Finset.univ.filter P).card:ℝ)/C-(1/4)*(((Finset.univ.filter Q).card:ℝ)/C)|≤_
  have he : |((Finset.univ.filter P).card:ℝ)/C-(1/4)*(((Finset.univ.filter Q).card:ℝ)/C)| =
    |((Finset.univ.filter P).card:ℝ)-(1/4)*((Finset.univ.filter Q).card:ℝ)|/C := by
    have he' : ((Finset.univ.filter P).card:ℝ)/C-(1/4)*(((Finset.univ.filter Q).card:ℝ)/C) =
      (((Finset.univ.filter P).card:ℝ)-(1/4)*((Finset.univ.filter Q).card:ℝ))/C := by ring
    rw [he',abs_div,abs_of_pos hC]
  rw [he]
  apply (div_le_iff₀ hC).2
  have h := hb
  rw [Finset.card_univ] at h
  change |((Finset.univ.filter P).card:ℝ)-(1/4)*((Finset.univ.filter Q).card:ℝ)|≤
    16/A*C+(Finset.univ.filter (fun w => ¬G (key w))).card at h
  have hC0 : (Fintype.card (DyckN n):ℝ)≠0 := ne_of_gt hC
  convert h using 1
  have hCe : C=(Fintype.card (DyckN n):ℝ) := rfl
  rw [hCe]
  field_simp
  congr 4
  ext w
  simp

end Pantone

namespace Pantone

theorem dyck_moment_error (n L : ℕ) (A : ℝ) (hn : 4≤n) (hL : L≤n)
    (hA : 16≤A) (hLA : (L:ℝ)=A^4) (hL₀ : 1≤L) :
    |finiteProb (fun w : DyckN n => UpperEvent w ∧ LowerEvent w)-
      (1/4)*finiteProb (fun w : DyckN n => LowerEvent w)|≤
      16/A+16*((4*(L+2)+1:ℕ):ℝ)^3/n +
      6*(n:ℝ)*((n:ℝ)+1)*Real.exp (-A^2/4) := by
  let P := fun w : DyckN n => heightAt w (n-2)≤4*(L+2)
  let Q := fun w : DyckN n => BadExtended A (L+2) (extendedList w (n-2) (L+2))
  have hbad : finiteProb (fun w : DyckN n => ¬GoodWindowKey A L (makeWindowKey L w)) ≤
      finiteProb P+finiteProb Q := by
    apply (finiteProb_mono _ (fun w => P w∨Q w) ?_).trans (finiteProb_union P Q)
    intro w hw
    rw [goodWindow_key_iff L A w (by omega) hL] at hw
    by_contra h
    push Not at h
    exact hw ⟨by dsimp [P] at h; omega,h.2⟩
  have hp : finiteProb P≤16*((4*(L+2)+1:ℕ):ℝ)^3/n := by
    unfold finiteProb P
    rw [dyck_card_catalan]
    have hh := low_height_count n (4*(L+2)) hn
    push_cast at hh ⊢
    exact hh
  have hq : finiteProb Q≤6*(n:ℝ)*((n:ℝ)+1)*Real.exp (-A^2/4) := by
    unfold finiteProb Q
    rw [dyck_card_catalan]
    exact badExtended_dyck_bound n (n-2) (L+2) A hn hA
      (by push_cast; linarith) (by omega) (by omega)
  have hm := dyck_moment_fiber_bound n L A hn hL hA hLA
  linarith only [hm,hbad,hp,hq]


end Pantone
