import Modules.WindowCoordinates

open DyckStep

namespace Pantone

theorem prefixBalance_short (u d : ℕ) (w : List DyckStep)
    (h : d+w.length ≤ u) : PrefixBalance u d w := by
  intro k
  have hc := count_length (w.take k)
  have hl : (w.take k).length ≤ w.length := by rw [List.length_take]; exact min_le_right _ _
  omega

theorem window_replace_nonnegative (p z z' q : List DyckStep)
    (h : Nonnegative (p ++ z ++ q))
    (hu : z.count U = z'.count U)
    (hd : z.count D = z'.count D)
    (hh : p.count D + z'.length ≤ p.count U) :
    Nonnegative (p ++ z' ++ q) := by
  have hp : PrefixBalance 0 0 (p ++ z ++ q) := by
    simpa [PrefixBalance, Nonnegative] using h
  rw [List.append_assoc, prefixBalance_append, prefixBalance_append] at hp
  have hmid := prefixBalance_short (p.count U) (p.count D) z' hh
  have hq := hp.2.2
  simp only [Nat.zero_add] at hq
  rw [hu, hd] at hq
  have hnew : PrefixBalance 0 0 (p ++ (z' ++ q)) := by
    rw [prefixBalance_append, prefixBalance_append]
    exact ⟨hp.1, by simpa using hmid, by simpa using hq⟩
  simpa [PrefixBalance, Nonnegative, ← List.append_assoc] using hnew

def windowReplace {n : ℕ} (w : DyckN n) (p z z' q : List DyckStep)
    (hs : w.1.toList = p ++ z ++ q)
    (hu : z.count U = z'.count U)
    (hd : z.count D = z'.count D)
    (hh : p.count D + z'.length ≤ p.count U) : DyckN n := by
  have hbal := w.1.count_U_eq_count_D
  rw [hs] at hbal
  have hb : (p ++ z' ++ q).count U = (p ++ z' ++ q).count D := by
    simpa [List.count_append, hu, hd] using hbal
  have hnon := window_replace_nonnegative p z z' q
    (hs ▸ w.1.count_D_le_count_U) hu hd hh
  refine ⟨⟨p ++ z' ++ q, hb, hnon⟩, ?_⟩
  change (p ++ z' ++ q).count U = n
  have hlen := w.2
  change w.1.toList.count U = n at hlen
  rw [hs] at hlen
  simpa [List.count_append, hu] using hlen

@[simp] theorem windowReplace_word {n : ℕ} (w : DyckN n) (p z z' q : List DyckStep)
    (hs : w.1.toList = p ++ z ++ q)
    (hu : z.count U = z'.count U)
    (hd : z.count D = z'.count D)
    (hh : p.count D + z'.length ≤ p.count U) :
    (windowReplace w p z z' q hs hu hd hh).1.toList = p ++ z' ++ q := rfl

theorem window_length_eq {z z' : List DyckStep}
    (hu : z.count U = z'.count U) (hd : z.count D = z'.count D) :
    z.length = z'.length := by
  have h₁ := count_length z
  have h₂ := count_length z'
  omega

theorem window_prefix_count_outside (p z z' q : List DyckStep)
    (hu : z.count U = z'.count U) (hd : z.count D = z'.count D)
    (t : ℕ) (ht : t ≤ p.length ∨ p.length+z.length ≤ t) (a : DyckStep) :
    ((p ++ z ++ q).take t).count a = ((p ++ z' ++ q).take t).count a := by
  rcases ht with ht | ht
  · rw [List.append_assoc, List.append_assoc,
      List.take_append_of_le_length ht, List.take_append_of_le_length ht]
  · have he := window_length_eq hu hd
    have ht₁ : (p++z).length ≤ t := by simp; omega
    have ht₂ : (p++z').length ≤ t := by simp; omega
    have htake₁ : (p++z++q).take t = p++z++q.take (t-(p++z).length) := by
      rw [List.take_append, List.take_of_length_le ht₁]
    have htake₂ : (p++z'++q).take t = p++z'++q.take (t-(p++z').length) := by
      rw [List.take_append, List.take_of_length_le ht₂]
    rw [htake₁, htake₂]
    simp only [List.length_append, he, List.count_append]
    cases a
    · rw [hu]
    · rw [hd]

theorem window_valley_outside (p z z' q : List DyckStep)
    (he : z.length = z'.length)
    (t : ℕ) (ht : t < p.length ∨ p.length+z.length < t) :
    ValleyAt (p ++ z ++ q) t ↔ ValleyAt (p ++ z' ++ q) t := by
  rcases ht with ht | ht
  · rw [List.append_assoc, List.append_assoc]
    unfold ValleyAt
    rw [List.getElem?_append_left (by omega : t-1 < p.length),
      List.getElem?_append_left ht, List.getElem?_append_left (by omega : t-1 < p.length),
      List.getElem?_append_left ht]
  · unfold ValleyAt
    rw [List.getElem?_append_right (by simp; omega : (p++z).length ≤ t-1),
      List.getElem?_append_right (by simp; omega : (p++z).length ≤ t),
      List.getElem?_append_right (by simp; omega : (p++z').length ≤ t-1),
      List.getElem?_append_right (by simp; omega : (p++z').length ≤ t)]
    simp [he]

theorem window_prefix_high (p z q : List DyckStep) (t H : ℕ)
    (ht₁ : p.length ≤ t) (ht₂ : t ≤ p.length+z.length)
    (hh : p.count D + z.length + H ≤ p.count U) :
    ((p++z++q).take t).count D + H ≤ ((p++z++q).take t).count U := by
  rw [List.take_append_of_le_length (by simp; omega), List.take_append,
    List.take_of_length_le ht₁]
  simp only [List.count_append]
  have hlen := List.length_take_le (t-p.length) z
  have hc := count_length (z.take (t-p.length))
  omega

end Pantone
