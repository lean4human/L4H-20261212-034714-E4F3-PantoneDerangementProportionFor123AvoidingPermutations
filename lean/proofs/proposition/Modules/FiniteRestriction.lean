import Modules.FiniteHoeffding

open scoped Classical

namespace Pantone

noncomputable def finiteProb {α : Type*} (P : α→Prop) : ℝ :=
  (Nat.card {x : α // P x}:ℝ)/Nat.card α

theorem finiteProb_filter {α : Type*} [Fintype α] (P : α→Prop) :
    finiteProb P=((Finset.univ.filter P).card:ℝ)/Fintype.card α := by
  unfold finiteProb
  rw [Nat.card_eq_fintype_card (α:=α)]
  congr 1
  exact_mod_cast (Nat.card_congr (Equiv.subtypeEquivRight (by
    intro a
    simp))).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))

theorem finiteProb_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α≃β)
    (P : β→Prop) :
    finiteProb (fun x => P (e x)) = finiteProb P := by
  unfold finiteProb
  rw [Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl)),Nat.card_congr e]

theorem finiteProb_product {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (P : α→Prop) :
    finiteProb (fun x : α×β => P x.1) = finiteProb P := by
  let e : {x : α×β // P x.1} ≃ {x : α // P x} × β := {
    toFun := fun x => (⟨x.1.1,x.2⟩,x.1.2)
    invFun := fun x => ⟨(x.1.1,x.2),x.1.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  unfold finiteProb
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α:=β)]
  push_cast
  have hn : (Fintype.card β:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_mul_right _ _ hn]

noncomputable def restrictFunctionEquiv {ι κ α : Type*} (f : ι→κ) (hf : Function.Injective f) :
    (κ→α) ≃ (ι→α) × (↥((Set.range f)ᶜ : Set κ)→α) := by
  let e : ι ⊕ ↥((Set.range f)ᶜ : Set κ) ≃ κ :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f))
  exact (Equiv.piCongrLeft (fun _ : κ => α) e).symm.trans
    (Equiv.sumPiEquivProdPi (fun _ => α))

theorem restrictFunctionEquiv_fst {ι κ α : Type*} (f : ι→κ) (hf : Function.Injective f)
    (w : κ→α) (i : ι) :
    (restrictFunctionEquiv (α:=α) f hf w).1 i=w (f i) := by
  rfl

theorem finiteProb_restrict {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Nonempty α]
    (f : ι→κ) (hf : Function.Injective f) (P : (ι→α)→Prop) :
    finiteProb (fun w : κ→α => P (w∘f)) = finiteProb P := by
  have : Fintype ((Set.range f)ᶜ : Set κ) := Fintype.ofFinite _
  let e := restrictFunctionEquiv (α:=α) f hf
  have he (w : κ→α) : (e w).1=w∘f := by
    funext i
    exact restrictFunctionEquiv_fst f hf w i
  calc
    _ = finiteProb (fun w : κ→α => P (e w).1) := by
      simp_rw [he]
    _ = finiteProb (fun w : (ι→α) × (↥((Set.range f)ᶜ : Set κ)→α) => P w.1) :=
      finiteProb_equiv e (fun w : (ι→α) × (↥((Set.range f)ᶜ : Set κ)→α) => P w.1)
    _ = _ := finiteProb_product P

theorem finiteProb_pairs {κ α : Type*} [Fintype κ] [Fintype α] [Nonempty α]
    (r : ℕ) (f : Fin r × Fin 2 → κ) (hf : Function.Injective f)
    (P : (Fin r → Fin 2 → α)→Prop) :
    finiteProb (fun w : κ→α => P (fun i j => w (f (i,j)))) = finiteProb P := by
  calc
    _ = finiteProb (fun w : Fin r × Fin 2 → α => P (fun i j => w (i,j))) :=
      finiteProb_restrict f hf (fun w : Fin r × Fin 2 → α => P (fun i j => w (i,j)))
    _ = _ := finiteProb_equiv (Equiv.curry (Fin r) (Fin 2) α) P


end Pantone

namespace Pantone

theorem finiteProb_mono {α : Type*} [Fintype α] (P Q : α→Prop)
    (h : ∀ a, P a → Q a) : finiteProb P≤finiteProb Q := by
  rw [finiteProb_filter,finiteProb_filter]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h a (Finset.mem_filter.mp ha).2⟩)

theorem finiteProb_union {α : Type*} [Fintype α] (P Q : α→Prop) :
    finiteProb (fun a => P a∨Q a) ≤ finiteProb P+finiteProb Q := by
  classical
  let f : {a : α // P a∨Q a} → ({a : α // P a} ⊕ {a : α // Q a}) :=
    fun a => if h : P a.1 then Sum.inl ⟨a.1,h⟩ else Sum.inr ⟨a.1,a.2.resolve_left h⟩
  let g : {a : α // P a} ⊕ {a : α // Q a} → α := Sum.elim Subtype.val Subtype.val
  have hg (a : {a : α // P a∨Q a}) : g (f a)=a.1 := by
    by_cases h : P a.1 <;> simp [f,g,h]
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    rw [←hg a,←hg b,h]
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum] at hc
  unfold finiteProb
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hc

end Pantone
