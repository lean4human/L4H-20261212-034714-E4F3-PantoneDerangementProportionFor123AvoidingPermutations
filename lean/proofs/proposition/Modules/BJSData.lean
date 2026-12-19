import Modules.BJS

namespace Pantone

structure BJSData (n : ℕ) where
  positions : Finset (Fin n)
  images : Finset (Fin n)
  card_eq : positions.card = images.card
  ordered : ∀ i : Fin positions.card,
    positions.orderEmbOfFin rfl i < images.orderEmbOfFin card_eq.symm i

namespace BJSData

def upperMatch {n : ℕ} (x : BJSData n) : x.positions ≃o x.images :=
  (x.positions.orderIsoOfFin rfl).symm.trans (x.images.orderIsoOfFin x.card_eq.symm)

theorem upperMatch_gt {n : ℕ} (x : BJSData n) (i : x.positions) :
    (i : Fin n) < (x.upperMatch i : Fin n) := by
  obtain ⟨k,rfl⟩ := (x.positions.orderIsoOfFin rfl).surjective i
  simpa [upperMatch,Finset.coe_orderIsoOfFin_apply] using x.ordered k

theorem compl_card {n : ℕ} (x : BJSData n) :
    x.positionsᶜ.card = x.imagesᶜ.card := by
  simp [Finset.card_compl,x.card_eq]

def lowerMatch {n : ℕ} (x : BJSData n) : (x.positionsᶜ : Finset (Fin n)) ≃o
    (x.imagesᶜ : Finset (Fin n)) :=
  (x.positionsᶜ.orderIsoOfFin rfl).symm.trans
    (x.imagesᶜ.orderIsoOfFin x.compl_card.symm)

theorem lowerMatch_le {n : ℕ} (x : BJSData n) (i : (x.positionsᶜ : Finset (Fin n))) :
    (x.lowerMatch i : Fin n) ≤ (i : Fin n) := by
  classical
  by_contra hn
  have hgt : (i : Fin n) < (x.lowerMatch i : Fin n) := lt_of_not_ge hn
  let A := Finset.Iic (i : Fin n)
  let p := x.positions.filter (fun j => j ≤ (i : Fin n))
  let q := x.images.filter (fun j => j ≤ (i : Fin n))
  have hqp : q.card ≤ p.card := by
    let f (j : q) : p :=
      let v : x.images := ⟨j.1,(Finset.mem_filter.mp j.2).1⟩
      ⟨x.upperMatch.symm v, Finset.mem_filter.mpr ⟨(x.upperMatch.symm v).2, by
        have h := x.upperMatch_gt (x.upperMatch.symm v)
        rw [OrderIso.apply_symm_apply] at h
        exact (le_of_lt h).trans (Finset.mem_filter.mp j.2).2⟩⟩
    apply Finset.card_le_card_of_injective (f := f)
    intro a b hab
    apply Subtype.ext
    have he := congrArg Subtype.val hab
    change (x.upperMatch.symm _ : Fin n) = (x.upperMatch.symm _ : Fin n) at he
    have hh := x.upperMatch.symm.injective (Subtype.ext he)
    exact congrArg (fun z : x.images => z.1) hh
  let p' := x.positionsᶜ.filter (fun j => j ≤ (i : Fin n))
  let q' := x.imagesᶜ.filter (fun j => j ≤ (i : Fin n))
  have hpp : p.card + p'.card = A.card := by
    have hdis : Disjoint p p' := Finset.disjoint_left.mpr (by
      intro j hj hj'
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hj').1) (Finset.mem_filter.mp hj).1)
    rw [← Finset.card_union_of_disjoint hdis]
    congr 1
    ext j
    simp [p,p',A]
    tauto
  have hqq : q.card + q'.card = A.card := by
    have hdis : Disjoint q q' := Finset.disjoint_left.mpr (by
      intro j hj hj'
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hj').1) (Finset.mem_filter.mp hj).1)
    rw [← Finset.card_union_of_disjoint hdis]
    congr 1
    ext j
    simp [q,q',A]
    tauto
  have hstrict : q'.card < p'.card := by
    have hi : (i : Fin n) ∈ p' := Finset.mem_filter.mpr ⟨i.2,le_rfl⟩
    have hinj : q'.card ≤ (p'.erase (i : Fin n)).card := by
      let f (j : q') : ↥(p'.erase (i : Fin n)) :=
        let v : (x.imagesᶜ : Finset (Fin n)) := ⟨j.1,(Finset.mem_filter.mp j.2).1⟩
        ⟨x.lowerMatch.symm v, by
          have hlt : v < x.lowerMatch i := by
            change (v : Fin n) < (x.lowerMatch i : Fin n)
            exact lt_of_le_of_lt (Finset.mem_filter.mp j.2).2 hgt
          have hsmall := x.lowerMatch.symm.strictMono hlt
          rw [OrderIso.symm_apply_apply] at hsmall
          apply Finset.mem_erase.mpr
          exact ⟨ne_of_lt hsmall,Finset.mem_filter.mpr ⟨(x.lowerMatch.symm v).2,le_of_lt hsmall⟩⟩⟩
      apply Finset.card_le_card_of_injective (f := f)
      intro a b hab
      apply Subtype.ext
      have he := congrArg Subtype.val hab
      change (x.lowerMatch.symm _ : Fin n) = (x.lowerMatch.symm _ : Fin n) at he
      have hh := x.lowerMatch.symm.injective (Subtype.ext he)
      exact congrArg (fun z : (x.imagesᶜ : Finset (Fin n)) => z.1) hh
    rw [Finset.card_erase_of_mem hi] at hinj
    have hpos := Finset.card_pos.mpr ⟨_,hi⟩
    omega
  omega

def lowerMatchNot {n : ℕ} (x : BJSData n) :
    {i : Fin n // i ∉ x.positions} ≃ {i : Fin n // i ∉ x.images} :=
  ((Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)).trans
    x.lowerMatch.toEquiv).trans (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl))

def toPerm {n : ℕ} (x : BJSData n) : Equiv.Perm (Fin n) :=
  Equiv.subtypeCongr x.upperMatch.toEquiv x.lowerMatchNot

theorem toPerm_upper {n : ℕ} (x : BJSData n) {i : Fin n} (hi : i ∈ x.positions) :
    x.toPerm i = (x.upperMatch ⟨i,hi⟩ : Fin n) := by
  simp [toPerm,Equiv.subtypeCongr,hi]

theorem toPerm_lower {n : ℕ} (x : BJSData n) {i : Fin n} (hi : i ∉ x.positions) :
    x.toPerm i = (x.lowerMatch ⟨i,Finset.mem_compl.mpr hi⟩ : Fin n) := by
  simp [toPerm,Equiv.subtypeCongr,lowerMatchNot,hi,Equiv.subtypeEquivRight]
  rfl

theorem toPerm_excedance {n : ℕ} (x : BJSData n) (i : Fin n) :
    i < x.toPerm i ↔ i ∈ x.positions := by
  by_cases hi : i ∈ x.positions
  · rw [toPerm_upper x hi]
    exact ⟨fun _ => hi,fun _ => x.upperMatch_gt ⟨i,hi⟩⟩
  · rw [toPerm_lower x hi]
    have h := x.lowerMatch_le ⟨i,Finset.mem_compl.mpr hi⟩
    exact ⟨fun hlt => False.elim (not_lt_of_ge h hlt),fun hmem => False.elim (hi hmem)⟩

theorem toPerm_avoids {n : ℕ} (x : BJSData n) : avoids321 n x.toPerm := by
  apply avoids321_iff_two_increasing.mpr
  constructor
  · intro i j hij hi hj
    have hi' := (x.toPerm_excedance i).mp hi
    have hj' := (x.toPerm_excedance j).mp hj
    rw [toPerm_upper x hi',toPerm_upper x hj']
    exact x.upperMatch.strictMono (show (⟨i,hi'⟩ : x.positions) < ⟨j,hj'⟩ from hij)
  · intro i j hij hi hj
    have hi' : i ∉ x.positions := fun h => not_lt_of_ge hi ((x.toPerm_excedance i).mpr h)
    have hj' : j ∉ x.positions := fun h => not_lt_of_ge hj ((x.toPerm_excedance j).mpr h)
    rw [toPerm_lower x hi',toPerm_lower x hj']
    exact x.lowerMatch.strictMono
      (show (⟨i,Finset.mem_compl.mpr hi'⟩ : (x.positionsᶜ : Finset (Fin n))) <
        ⟨j,Finset.mem_compl.mpr hj'⟩ from hij)

def exceedSet {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i < p i)

theorem mem_exceedSet {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ exceedSet p ↔ i < p i := by simp [exceedSet]

noncomputable def ofPerm {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : avoids321 n p) : BJSData n := by
  classical
  let s := exceedSet p
  let t := s.image p
  have hcard : t.card = s.card := Finset.card_image_of_injective _ p.injective
  have hmatch : (fun i : Fin s.card => p (s.orderEmbOfFin rfl i)) =
      t.orderEmbOfFin hcard := by
    apply Finset.orderEmbOfFin_unique hcard
    · intro i
      exact Finset.mem_image.mpr ⟨_,s.orderEmbOfFin_mem rfl i,rfl⟩
    · intro i j hij
      exact excedances_increasing hp ((s.orderEmbOfFin rfl).strictMono hij)
        ((mem_exceedSet p _).mp (s.orderEmbOfFin_mem rfl i))
        ((mem_exceedSet p _).mp (s.orderEmbOfFin_mem rfl j))
  refine ⟨s,t,hcard.symm,?_⟩
  intro i
  rw [← hmatch]
  exact (mem_exceedSet p _).mp (s.orderEmbOfFin_mem rfl i)

theorem toPerm_ofPerm {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : avoids321 n p) :
    (ofPerm p hp).toPerm = p := by
  classical
  let x := ofPerm p hp
  have him : x.images = x.positions.image p := rfl
  have hmatchU : (fun i : Fin x.positions.card => p (x.positions.orderEmbOfFin rfl i)) =
      x.images.orderEmbOfFin x.card_eq.symm := by
    apply Finset.orderEmbOfFin_unique x.card_eq.symm
    · intro i
      rw [him]
      exact Finset.mem_image.mpr ⟨_,x.positions.orderEmbOfFin_mem rfl i,rfl⟩
    · intro i j hij
      have hi := x.positions.orderEmbOfFin_mem rfl i
      have hj := x.positions.orderEmbOfFin_mem rfl j
      change _ ∈ exceedSet p at hi hj
      rw [mem_exceedSet] at hi hj
      exact excedances_increasing hp ((x.positions.orderEmbOfFin rfl).strictMono hij) hi hj
  have hmatchL : (fun i : Fin x.positionsᶜ.card => p (x.positionsᶜ.orderEmbOfFin rfl i)) =
      x.imagesᶜ.orderEmbOfFin x.compl_card.symm := by
    apply Finset.orderEmbOfFin_unique x.compl_card.symm
    · intro i
      have hi := Finset.mem_compl.mp (x.positionsᶜ.orderEmbOfFin_mem rfl i)
      apply Finset.mem_compl.mpr
      rw [him]
      intro h
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
      exact hi (p.injective he ▸ ha)
    · intro i j hij
      have hi := Finset.mem_compl.mp (x.positionsᶜ.orderEmbOfFin_mem rfl i)
      have hj := Finset.mem_compl.mp (x.positionsᶜ.orderEmbOfFin_mem rfl j)
      change _ ∉ exceedSet p at hi hj
      rw [mem_exceedSet] at hi hj
      exact nonexcedances_increasing hp ((x.positionsᶜ.orderEmbOfFin rfl).strictMono hij)
        (le_of_not_gt hi) (le_of_not_gt hj)
  change x.toPerm = p
  ext i
  by_cases hi : i ∈ x.positions
  · obtain ⟨k,hk⟩ := (x.positions.orderIsoOfFin rfl).surjective ⟨i,hi⟩
    rw [toPerm_upper x hi,← hk]
    have he := congrFun hmatchU k
    have hki : (x.positions.orderEmbOfFin rfl) k = i := congrArg (fun z : x.positions => z.1) hk
    simpa [upperMatch,Finset.coe_orderIsoOfFin_apply, hki] using congrArg Fin.val he.symm
  · obtain ⟨k,hk⟩ := (x.positionsᶜ.orderIsoOfFin rfl).surjective
      ⟨i,Finset.mem_compl.mpr hi⟩
    rw [toPerm_lower x hi,← hk]
    have he := congrFun hmatchL k
    have hki : (x.positionsᶜ.orderEmbOfFin rfl) k = i := congrArg (fun z : (x.positionsᶜ : Finset (Fin n)) => z.1) hk
    simpa [lowerMatch,Finset.coe_orderIsoOfFin_apply,hki] using congrArg Fin.val he.symm

theorem ext' {n : ℕ} {x y : BJSData n} (hpos : x.positions = y.positions)
    (him : x.images = y.images) : x = y := by
  cases x
  cases y
  simp_all

theorem ofPerm_toPerm {n : ℕ} (x : BJSData n) :
    ofPerm x.toPerm (x.toPerm_avoids) = x := by
  classical
  apply ext'
  · change exceedSet x.toPerm = x.positions
    ext i
    rw [mem_exceedSet,toPerm_excedance]
  · change (exceedSet x.toPerm).image x.toPerm = x.images
    have hpos : exceedSet x.toPerm = x.positions := by
      ext i
      rw [mem_exceedSet,toPerm_excedance]
    rw [hpos]
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      rw [toPerm_upper x hi]
      exact (x.upperMatch ⟨i,hi⟩).2
    · intro hj
      obtain ⟨v,hv⟩ := x.upperMatch.surjective ⟨j,hj⟩
      exact Finset.mem_image.mpr ⟨v.1,v.2,
        (toPerm_upper x v.2).trans (congrArg (fun z : x.images => z.1) hv)⟩

noncomputable def permEquiv (n : ℕ) :
    {p : Equiv.Perm (Fin n) // avoids321 n p} ≃ BJSData n where
  toFun p := ofPerm p.1 p.2
  invFun x := ⟨x.toPerm,x.toPerm_avoids⟩
  left_inv p := Subtype.ext (toPerm_ofPerm p.1 p.2)
  right_inv x := ofPerm_toPerm x

end BJSData
end Pantone
