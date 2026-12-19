import Modules.BallotFormula

namespace Pantone

theorem centralBinom_square_bound (m : ℕ) :
    ((m:ℝ)+1)*(Nat.centralBinom m:ℝ)^2 ≤ 16^m := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
    let x : ℝ := m
    let b : ℝ := Nat.centralBinom m
    let c : ℝ := Nat.centralBinom (m+1)
    have hx : 0≤x := by positivity
    have he : (x+1)*c=2*(2*x+1)*b := by
      dsimp [x,b,c]
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hcomp : (x+2)*(2*x+1)^2≤4*(x+1)^3 := by nlinarith
    have he2 : (x+2)*c^2*(x+1)^2 = (x+2)*(2*(2*x+1)*b)^2 := by
      calc
        _ = (x+2)*((x+1)*c)^2 := by ring
        _ = _ := by rw [he]
    have ht : (x+2)*c^2*(x+1)^2 ≤ 16*((16:ℝ)^m)*(x+1)^2 := by
      rw [he2]
      calc
        _ = 4*((x+2)*(2*x+1)^2)*b^2 := by ring
        _ ≤ 4*(4*(x+1)^3)*b^2 := by gcongr
        _ = 16*((x+1)*b^2)*(x+1)^2 := by ring
        _ ≤ 16*((16:ℝ)^m)*(x+1)^2 := by gcongr
    have hpos : 0<(x+1)^2 := by positivity
    have hfin := (mul_le_mul_iff_left₀ hpos).mp ht
    push_cast
    rw [pow_succ]
    change (x+1+1)*c^2≤(16:ℝ)^m*16
    linarith

theorem choose_square_bound (k d : ℕ) :
    ((k:ℝ)+1)*(k.choose d:ℝ)^2≤2*4^k := by
  obtain ⟨m,hm⟩ : ∃ m, k=2*m ∨ k=2*m+1 := ⟨k/2,by omega⟩
  rcases hm with rfl|rfl
  · have hb := centralBinom_square_bound m
    have hchoose : ((2*m).choose d:ℝ)≤(Nat.centralBinom m:ℝ) := by
      exact_mod_cast Nat.choose_le_centralBinom d m
    have hnon : 0≤((2*m).choose d:ℝ) := by positivity
    have hc : ((2*m).choose d:ℝ)^2≤(Nat.centralBinom m:ℝ)^2 := by gcongr
    push_cast
    rw [pow_mul]
    norm_num
    calc
      _ ≤ (2*(m:ℝ)+1)*(Nat.centralBinom m:ℝ)^2 := by gcongr
      _ ≤ 2*(((m:ℝ)+1)*(Nat.centralBinom m:ℝ)^2) := by nlinarith [sq_nonneg (Nat.centralBinom m:ℝ)]
      _ ≤ _ := by linarith
  · have hmiddle : (2*m+1).choose d≤(2*m+1).choose m := by
      have h := Nat.choose_le_middle d (2*m+1)
      rwa [show (2*m+1)/2=m by omega] at h
    have hsym : (2*m+1).choose (m+1)=(2*m+1).choose m := by
      have h := Nat.choose_symm (n:=2*m+1) (k:=m+1) (by omega)
      rw [show 2*m+1-(m+1)=m by omega] at h
      exact h.symm
    have hdouble : Nat.centralBinom (m+1)=2*((2*m+1).choose m) := by
      unfold Nat.centralBinom
      rw [show 2*(m+1)=2*m+1+1 by omega,Nat.choose_succ_succ',hsym]
      omega
    have hc : (2:ℝ)*((2*m+1).choose d:ℝ)≤(Nat.centralBinom (m+1):ℝ) := by
      exact_mod_cast (by omega : 2*((2*m+1).choose d)≤Nat.centralBinom (m+1))
    have hsq : (2*((2*m+1).choose d:ℝ))^2≤(Nat.centralBinom (m+1):ℝ)^2 := by gcongr
    have hb := centralBinom_square_bound (m+1)
    have hb' : ((m:ℝ)+2)*(Nat.centralBinom (m+1):ℝ)^2≤(16:ℝ)^m*16 := by
      rw [show (16:ℝ)^(m+1)=(16:ℝ)^m*16 by rw [pow_succ]] at hb
      push_cast at hb
      simpa [pow_two,add_assoc,one_add_one_eq_two] using hb
    have hpow : (4:ℝ)^(2*m+1)=16^m*4 := by
      rw [pow_add,pow_mul]
      norm_num
    rw [hpow]
    push_cast
    have ht : ((m:ℝ)+2)*(2*((2*m+1).choose d:ℝ))^2≤(16:ℝ)^m*16 := by
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hb'
    have hnon : 0≤((2*m+1).choose d:ℝ)^2 := by positivity
    nlinarith only [ht,hnon]


end Pantone
