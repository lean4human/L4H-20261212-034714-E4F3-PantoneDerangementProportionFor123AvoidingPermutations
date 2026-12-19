import Mathlib

open DyckStep

namespace Pantone

abbrev DyckN (n : ℕ) := { p : DyckWord // p.semilength = n }

theorem dyckN_card (n : ℕ) : Fintype.card (DyckN n) = catalan n :=
  DyckWord.card_dyckWord_semilength_eq_catalan n

def Balanced (l : List DyckStep) : Prop := l.count U = l.count D

def Nonnegative (l : List DyckStep) : Prop :=
  ∀ i, (l.take i).count D ≤ (l.take i).count U

theorem count_length (l : List DyckStep) : l.count U + l.count D = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp <;> omega

theorem pair_prefix (l r : List DyckStep) (a b : DyckStep) (hab : a ≠ b)
    (hl : Nonnegative (l++r))
    (hmid : (l++[a]).count D ≤ (l++[a]).count U) :
    Nonnegative (l++[a,b]++r) := by
  intro i
  by_cases h₁ : i ≤ l.length
  · rw [List.append_assoc, List.take_append_of_le_length h₁]
    simpa [List.take_append_of_le_length h₁] using hl i
  · by_cases h₂ : i = l.length+1
    · subst i
      rw [List.append_assoc,List.take_append, List.take_of_length_le (by omega), show l.length+1-l.length=1 by omega]
      simpa using hmid
    · have h₃ : l.length+2 ≤ i := by omega
      rw [List.take_append,List.take_of_length_le (by simp; omega)]
      have h := hl (i-2)
      rw [List.take_append,List.take_of_length_le (by omega)] at h
      have he : i-(l++[a,b]).length = i-2-l.length := by simp; omega
      rw [he]
      simp only [List.count_append]
      cases a <;> cases b <;> simp_all <;> omega

theorem pair_delete (l r : List DyckStep) (a b : DyckStep) (hab : a ≠ b)
    (h : Nonnegative (l++[a,b]++r)) : Nonnegative (l++r) := by
  intro i
  by_cases h₁ : i ≤ l.length
  · rw [List.take_append_of_le_length h₁]
    have hu := h i
    rw [List.append_assoc, List.take_append_of_le_length h₁] at hu
    exact hu
  · rw [List.take_append,List.take_of_length_le (by omega)]
    have hu := h (i+2)
    rw [List.take_append,List.take_of_length_le (by simp; omega)] at hu
    have he : i+2-(l++[a,b]).length = i-l.length := by simp
    rw [he] at hu
    simp only [List.count_append] at hu ⊢
    cases a <;> cases b <;> simp_all <;> omega

theorem dyck_pair_insert (p : DyckWord) (m : ℕ) (a b : DyckStep) (hab : a ≠ b)
    (h : ((p.toList.take m)++[a]).count D ≤ ((p.toList.take m)++[a]).count U) :
    ∃ q : DyckWord, q.toList = p.toList.take m ++ [a,b] ++ p.toList.drop m ∧
      q.semilength = p.semilength+1 := by
  let l := p.toList.take m
  let r := p.toList.drop m
  have hsplit : l++r=p.toList := List.take_append_drop _ _
  have hbal : (l++[a,b]++r).count U = (l++[a,b]++r).count D := by
    have hb := p.count_U_eq_count_D
    rw [← hsplit,List.count_append,List.count_append] at hb
    simp only [List.count_append]
    cases a <;> cases b <;> simp_all <;> omega
  have hnon : Nonnegative (l++[a,b]++r) :=
    pair_prefix l r a b hab (hsplit ▸ p.count_D_le_count_U) h
  let q : DyckWord := ⟨l++[a,b]++r,hbal,hnon⟩
  refine ⟨q,rfl,?_⟩
  change (l++[a,b]++r).count U = p.toList.count U + 1
  rw [← hsplit]
  simp only [List.count_append]
  cases a <;> cases b <;> simp_all <;> omega

def CenteredPair (q : DyckN (m+1)) (a b : DyckStep) : Prop :=
  ∃ l r : List DyckStep, l.length = m ∧ q.1.toList = l++[a,b]++r

def MidpointAllows (p : DyckN m) (a : DyckStep) : Prop :=
  ((p.1.toList.take m)++[a]).count D ≤ ((p.1.toList.take m)++[a]).count U

theorem dyckN_length {m : ℕ} (p : DyckN m) : p.1.toList.length = 2*m := by
  rw [← p.1.two_mul_semilength_eq_length, p.2]

theorem pair_insert_exists {m : ℕ} (a b : DyckStep) (hab : a ≠ b)
    (p : {p : DyckN m // MidpointAllows p a}) :
    ∃ q : {q : DyckN (m+1) // CenteredPair q a b},
      q.1.1.toList = p.1.1.toList.take m ++ [a,b] ++ p.1.1.toList.drop m := by
  obtain ⟨q,hq,hqn⟩ := dyck_pair_insert p.1.1 m a b hab p.2
  have hqd : q.semilength = m+1 := hqn.trans (by rw [p.1.2])
  refine ⟨⟨⟨q,hqd⟩,⟨p.1.1.toList.take m,p.1.1.toList.drop m,?_,hq⟩⟩,hq⟩
  rw [List.length_take,dyckN_length]
  omega

theorem pair_delete_exists {m : ℕ} (a b : DyckStep) (hab : a ≠ b)
    (q : {q : DyckN (m+1) // CenteredPair q a b}) :
    ∃ p : {p : DyckN m // MidpointAllows p a},
      q.1.1.toList = p.1.1.toList.take m ++ [a,b] ++ p.1.1.toList.drop m := by
  obtain ⟨l,r,hl,hq⟩ := q.2
  have hbal : (l++r).count U = (l++r).count D := by
    have h := q.1.1.count_U_eq_count_D
    rw [hq] at h
    simp only [List.count_append] at h ⊢
    cases a <;> cases b <;> simp_all <;> omega
  have hnon : Nonnegative (l++r) := pair_delete l r a b hab (hq ▸ q.1.1.count_D_le_count_U)
  let p : DyckWord := ⟨l++r,hbal,hnon⟩
  have hpm : p.semilength = m := by
    have h := q.1.2
    unfold DyckWord.semilength at h
    rw [hq] at h
    change (l++r).count U = m
    simp only [List.count_append] at h ⊢
    cases a <;> cases b <;> simp_all <;> omega
  have htake : p.toList.take m = l := by
    change (l++r).take m = l
    rw [← hl,List.take_append_length]
  have hdrop : p.toList.drop m = r := by
    change (l++r).drop m = r
    rw [← hl,List.drop_append_length]
  have hmid := q.1.1.count_D_le_count_U (m+1)
  rw [hq,List.append_assoc,List.take_append,List.take_of_length_le (by omega),
    hl,show m+1-m=1 by omega] at hmid
  refine ⟨⟨⟨p,hpm⟩,?_⟩,?_⟩
  · unfold MidpointAllows
    change (p.toList.take m++[a]).count D ≤ (p.toList.take m++[a]).count U
    rw [htake]
    simpa using hmid
  · change q.1.1.toList = p.toList.take m ++ [a,b] ++ p.toList.drop m
    rw [htake,hdrop,hq]

theorem pair_insert_injective {m : ℕ} {a b : DyckStep} (p r : DyckN m)
    (h : p.1.toList.take m ++ [a,b] ++ p.1.toList.drop m =
         r.1.toList.take m ++ [a,b] ++ r.1.toList.drop m) : p = r := by
  have hp : (p.1.toList.take m).length = m := by rw [List.length_take,dyckN_length]; omega
  have hr : (r.1.toList.take m).length = m := by rw [List.length_take,dyckN_length]; omega
  have ht := congrArg (List.take m) h
  rw [List.append_assoc,List.take_append_of_le_length (by omega),
    List.append_assoc,List.take_append_of_le_length (by omega),
    List.take_take,List.take_take,min_self] at ht
  have hd := congrArg (List.drop (m+2)) h
  have hpl : (p.1.toList.take m++[a,b]).length = m+2 := by simp [hp]
  have hrl : (r.1.toList.take m++[a,b]).length = m+2 := by simp [hr]
  rw [← hpl] at hd
  rw [List.drop_append_length] at hd
  rw [hpl,← hrl,List.drop_append_length] at hd
  apply Subtype.ext
  apply DyckWord.ext
  rw [← List.take_append_drop m p.1.toList,← List.take_append_drop m r.1.toList,ht,hd]

noncomputable def centeredPairEquiv (m : ℕ) (a b : DyckStep) (hab : a ≠ b) :
    {p : DyckN m // MidpointAllows p a} ≃
      {q : DyckN (m+1) // CenteredPair q a b} := by
  classical
  let f := fun p : {p : DyckN m // MidpointAllows p a} =>
    Classical.choose (pair_insert_exists a b hab p)
  have hf : Function.Bijective f := by
    constructor
    · intro p r h
      apply Subtype.ext
      apply pair_insert_injective
      have hp := Classical.choose_spec (pair_insert_exists a b hab p)
      have hr := Classical.choose_spec (pair_insert_exists a b hab r)
      change f p = f r at h
      change (f p).1.1.toList = _ at hp
      change (f r).1.1.toList = _ at hr
      rw [h] at hp
      exact hp.symm.trans hr
    · intro q
      obtain ⟨p,hp⟩ := pair_delete_exists a b hab q
      refine ⟨p,?_⟩
      apply Subtype.ext
      apply Subtype.ext
      apply DyckWord.ext
      exact (Classical.choose_spec (pair_insert_exists a b hab p)).trans hp.symm
  exact Equiv.ofBijective f hf

def MidpointBalanced {m : ℕ} (p : DyckN m) : Prop :=
  (p.1.toList.take m).count U = (p.1.toList.take m).count D

theorem midpoint_length {m : ℕ} (p : DyckN m) :
    (p.1.toList.take m).length = m := by
  rw [List.length_take,dyckN_length]
  omega

theorem midpoint_balance_even {m : ℕ} {p : DyckN m}
    (h : MidpointBalanced p) : m % 2 = 0 := by
  have hc := count_length (p.1.toList.take m)
  rw [midpoint_length] at hc
  unfold MidpointBalanced at h
  omega

theorem midpointAllows_up {m : ℕ} (p : DyckN m) : MidpointAllows p U := by
  have h := p.1.count_D_le_count_U m
  unfold MidpointAllows
  simp
  omega

theorem midpointAllows_down {m : ℕ} (p : DyckN m) :
    MidpointAllows p D ↔ ¬ MidpointBalanced p := by
  have h := p.1.count_D_le_count_U m
  unfold MidpointAllows MidpointBalanced
  simp
  omega

noncomputable def midpointBalancedEquiv (k : ℕ) :
    {p : DyckN (2*k) // MidpointBalanced p} ≃ (DyckN k × DyckN k) := by
  classical
  let f (p : {p : DyckN (2*k) // MidpointBalanced p}) : DyckN k × DyckN k :=
    let left := p.1.1.take (2*k) p.2
    let right := p.1.1.drop (2*k) p.2
    have hleft : left.semilength = k := by
      have h := left.two_mul_semilength_eq_length
      change 2*left.semilength = (p.1.1.toList.take (2*k)).length at h
      rw [midpoint_length] at h
      omega
    have hright : right.semilength = k := by
      have h := right.two_mul_semilength_eq_length
      change 2*right.semilength = (p.1.1.toList.drop (2*k)).length at h
      rw [List.length_drop,dyckN_length] at h
      omega
    (⟨left,hleft⟩,⟨right,hright⟩)
  let g (pair : DyckN k × DyckN k) : {p : DyckN (2*k) // MidpointBalanced p} :=
    let p := pair.1.1+pair.2.1
    have hp : p.semilength = 2*k := by
      change (pair.1.1.toList ++ pair.2.1.toList).count U = 2*k
      rw [List.count_append]
      change pair.1.1.semilength + pair.2.1.semilength = 2*k
      rw [pair.1.2,pair.2.2]
      omega
    have hbal : MidpointBalanced (⟨p,hp⟩ : DyckN (2*k)) := by
      change ((pair.1.1.toList++pair.2.1.toList).take (2*k)).count U =
        ((pair.1.1.toList++pair.2.1.toList).take (2*k)).count D
      rw [← dyckN_length pair.1,List.take_append_length]
      exact pair.1.1.count_U_eq_count_D
    ⟨⟨p,hp⟩,hbal⟩
  refine ⟨f,g,?_,?_⟩
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    apply DyckWord.ext
    change p.1.1.toList.take (2*k) ++ p.1.1.toList.drop (2*k) = p.1.1.toList
    exact List.take_append_drop _ _
  · intro pair
    apply Prod.ext
    · apply Subtype.ext
      apply DyckWord.ext
      change (pair.1.1.toList++pair.2.1.toList).take (2*k) = pair.1.1.toList
      rw [← dyckN_length pair.1,List.take_append_length]
    · apply Subtype.ext
      apply DyckWord.ext
      change (pair.1.1.toList++pair.2.1.toList).drop (2*k) = pair.2.1.toList
      rw [← dyckN_length pair.1,List.drop_append_length]

theorem midpoint_balanced_card (m : ℕ) :
    Nat.card {p : DyckN m // MidpointBalanced p} =
      if m % 2 = 0 then catalan (m/2)^2 else 0 := by
  classical
  split
  · rename_i h
    have hm : m=2*(m/2) := by omega
    obtain ⟨k,rfl⟩ : ∃ k, m=2*k := ⟨m/2,hm⟩
    rw [Nat.card_congr (midpointBalancedEquiv k)]
    simp [Nat.card_eq_fintype_card,dyckN_card,sq]
  · rename_i h
    have : IsEmpty {p : DyckN m // MidpointBalanced p} :=
      ⟨fun p => h (midpoint_balance_even p.2)⟩
    simp [Nat.card_eq_fintype_card]

theorem midpoint_valley_card (m : ℕ) :
    Nat.card {q : DyckN (m+1) // CenteredPair q D U} =
      catalan m - if m % 2 = 0 then catalan (m/2)^2 else 0 := by
  classical
  rw [← Nat.card_congr (centeredPairEquiv m D U (by decide))]
  have e : {p : DyckN m // MidpointAllows p D} ≃ {p : DyckN m // ¬MidpointBalanced p} :=
    Equiv.subtypeEquivRight midpointAllows_down
  rw [Nat.card_congr e]
  rw [← midpoint_balanced_card]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,dyckN_card]

theorem midpoint_peak_card (m : ℕ) :
    Nat.card {q : DyckN (m+1) // CenteredPair q U D} = catalan m := by
  classical
  rw [← Nat.card_congr (centeredPairEquiv m U D (by decide))]
  let e : {p : DyckN m // MidpointAllows p U} ≃ DyckN m :=
    Equiv.subtypeUnivEquiv midpointAllows_up
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,dyckN_card]

end Pantone
