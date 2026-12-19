import Modules.HeightBound

open DyckStep
open scoped BigOperators

namespace Pantone

def heightAt {n : ℕ} (w : DyckN n) (k : ℕ) : ℕ :=
  (w.1.toList.take k).count U - (w.1.toList.take k).count D

theorem height_fiber_count (n h : ℕ) (hn : 4≤n) :
    (Nat.card {w : DyckN n // heightAt w (n-2)=h}:ℝ) /
      (catalan n:ℝ) ≤ 16*((h:ℝ)+1)^2/(n:ℝ) := by
  classical
  by_cases hex : Nonempty {w : DyckN n // heightAt w (n-2)=h}
  · obtain ⟨w⟩ := hex
    let u := (w.1.1.toList.take (n-2)).count U
    let d := (w.1.1.toList.take (n-2)).count D
    have hdu : d≤u := w.1.1.count_D_le_count_U (n-2)
    have hsum : u+d=n-2 := by
      change (w.1.1.toList.take (n-2)).count U+(w.1.1.toList.take (n-2)).count D=n-2
      rw [count_length,List.length_take,dyckN_length,min_eq_left (by omega)]
    have hh : u-d=h := w.2
    let e : {w : DyckN n // heightAt w (n-2)=h} ≃ DyckPrefixCount n (n-2) u d :=
      Equiv.subtypeEquivRight (by
        intro w'
        have hs : (w'.1.toList.take (n-2)).count U+
            (w'.1.toList.take (n-2)).count D=n-2 := by
          rw [count_length,List.length_take,dyckN_length,min_eq_left (by omega)]
        have hd := w'.1.count_D_le_count_U (n-2)
        unfold heightAt
        constructor
        · intro hv
          exact ⟨by omega,by omega⟩
        · rintro ⟨hu,hd'⟩
          rw [hu,hd',hh])
    rw [Nat.card_congr e]
    have hcard := dyckSplit_card_bound n (n-2) u d
    have hc : (Nat.card (DyckPrefixCount n (n-2) u d):ℝ)≤
      (ballotCount u d:ℝ)*(ballotCount (n-d) (n-u):ℝ) := by exact_mod_cast hcard
    apply (div_le_div_of_nonneg_right hc (by positivity : 0≤(catalan n:ℝ))).trans
    rw [←hh]
    exact middle_ballot_pair n u d hn hsum hdu
  · have : IsEmpty {w : DyckN n // heightAt w (n-2)=h} := ⟨fun w => hex ⟨w⟩⟩
    rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]
    positivity

theorem low_height_count (n H : ℕ) (hn : 4≤n) :
    (Nat.card {w : DyckN n // heightAt w (n-2)≤H}:ℝ) /
      (catalan n:ℝ) ≤ 16*((H:ℝ)+1)^3/(n:ℝ) := by
  classical
  let s := (Finset.univ : Finset (DyckN n))
  let f := fun w : DyckN n => heightAt w (n-2)
  let t := Finset.range (H+1)
  have hs : Nat.card {w : DyckN n // heightAt w (n-2)≤H} =
      (s.filter (fun w => f w∈t)).card := by
    let e : {w : DyckN n // heightAt w (n-2)≤H} ≃ ↥(s.filter (fun w => f w∈t)) :=
      Equiv.subtypeEquivRight (by intro w; simp [s,f,t])
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [hs,←Finset.sum_card_fiberwise_eq_card_filter s t f]
  push_cast
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ h∈t,16*((h:ℝ)+1)^2/(n:ℝ) := by
      apply Finset.sum_le_sum
      intro h hh
      have hcard : Nat.card {w : DyckN n // heightAt w (n-2)=h} =
          (s.filter (fun w => f w=h)).card := by
        let e : {w : DyckN n // heightAt w (n-2)=h} ≃ ↥(s.filter (fun w => f w=h)) :=
          Equiv.subtypeEquivRight (by intro w; simp [s,f])
        rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
      rw [← hcard]
      exact height_fiber_count n h hn
    _ ≤ ∑ _h∈t,16*((H:ℝ)+1)^2/(n:ℝ) := by
      apply Finset.sum_le_sum
      intro h hh
      have hlt : h≤H := by
        change h∈Finset.range (H+1) at hh
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      have hle : (h:ℝ)≤H := by exact_mod_cast hlt
      gcongr
    _ = _ := by
      simp [t]
      ring


end Pantone
