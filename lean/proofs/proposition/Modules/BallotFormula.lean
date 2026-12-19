import Modules.BallotWords

namespace Pantone

theorem ballotCount_difference (u d : ℕ) (hdu : d≤u) :
    (ballotCount u d:ℤ) = (Nat.choose (u+d) d:ℤ) -
      (if d=0 then 0 else (Nat.choose (u+d) (d-1):ℤ)) := by
  induction u generalizing d with
  | zero =>
    have hd : d=0 := by omega
    subst d
    simp [ballotCount_zero]
  | succ u ihu =>
    induction d with
    | zero => simp [ballotCount_zero]
    | succ d ihd =>
      have h : d≤u := by omega
      have hleft : (ballotCount u (d+1):ℤ) =
          (Nat.choose (u+d+1) (d+1):ℤ)-(Nat.choose (u+d+1) d:ℤ) := by
        by_cases h' : d+1≤u
        · have ht := ihu (d+1) h'
          simpa [Nat.add_assoc] using ht
        · have he : u=d := by omega
          subst u
          have hz : ballotCount d (d+1)=0 := ballotCount_empty (by omega)
          rw [hz,Nat.cast_zero]
          have hs := Nat.choose_symm (n:=d+d+1) (k:=d+1) (by omega)
          rw [show d+d+1-(d+1)=d by omega] at hs
          exact sub_eq_zero.mpr (by exact_mod_cast hs.symm) |>.symm
      have hright := ihd (by omega)
      rw [ballotCount_recurrence u d h,Nat.cast_add,hleft,hright]
      cases d with
      | zero =>
        simp [Nat.add_assoc,Nat.choose_succ_succ]
        ring
      | succ d =>
        simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one] at *
        have h₁ : u+1+(d+1+1)=(u+d+2)+1 := by omega
        have h₂ : u+(d+1)+1=u+d+2 := by omega
        have h₃ : u+1+(d+1)=u+d+2 := by omega
        rw [h₁,h₂,h₃]
        change (Nat.choose (u+d+2) (d+2):ℤ)-(Nat.choose (u+d+2) (d+1):ℤ)+
          ((Nat.choose (u+d+2) (d+1):ℤ)-(Nat.choose (u+d+2) d:ℤ)) =
          (Nat.choose (u+d+2+1) (d+2):ℤ)-(Nat.choose (u+d+2+1) (d+1):ℤ)
        rw [Nat.choose_succ_succ' (u+d+2) (d+1),Nat.choose_succ_succ' (u+d+2) d]
        push_cast
        ring


end Pantone

namespace Pantone

theorem ballotCount_product (u d : ℕ) (hdu : d≤u) :
    (u+1)*ballotCount u d=(u-d+1)*(u+d).choose d := by
  cases d with
  | zero => simp [ballotCount_zero]
  | succ d =>
    have h := ballotCount_difference u (d+1) hdu
    simp at h
    have hc := Nat.choose_succ_right_eq (u+d+1) d
    rw [show u+d+1-d=u+1 by omega] at hc
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub hdu]
    have hc' := congrArg (fun n : ℕ => (n:ℤ)) hc
    push_cast at hc'
    rw [Nat.add_assoc] at hc'
    have hm := congrArg (fun x : ℤ => ((u:ℤ)+1)*x) h
    nlinarith only [hm,hc']


end Pantone
