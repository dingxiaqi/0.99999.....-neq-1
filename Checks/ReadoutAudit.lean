import Hyper
open DNT DNT.StopTail DNT.Nines Filter Hyperreal

namespace ReadoutAudit

def decode (s : Word) : ℚ := value s / (10:ℚ)^s.length

def left (n : ℕ) : ℚ := decode (List.replicate (n+1) 9)
def right (n : ℕ) : ℚ := decode (List.replicate n 0 ++ [1])

theorem raw (n : ℕ) : left n = N n ∧ right n = E n := by
  simp [left,right,decode,N,E,ClassicalChecks.nines,ClassicalChecks.digit,
        Whole.atStop,Whole.initial,StopTail.flush,value]

theorem raw_alignment (i j : ℕ) : left i + right j = 1 ↔ i = j := by
  rw [(raw i).1, (raw j).2, alignment]

theorem shadow : StopBridge.liftQ left < 1 ∧
    StopBridge.liftQ left + StopBridge.liftQ right = 1 ∧
    Infinitesimal (StopBridge.liftQ right) ∧ 0 < StopBridge.liftQ right := by
  rw [show left = N from funext fun i => (raw i).1,
      show right = E from funext fun i => (raw i).2,
      ← lift_readings.1, ← lift_readings.2]
  exact ⟨hyper_result.1, hyper_sum, hyper_result.2.2.2.1, hyper_result.2.2.1⟩

theorem late_all (i : ℕ) : left i + right (i+1) < 1 := by
  rw [(raw i).1, (raw (i+1)).2]
  linarith [late i (i+1) (Nat.lt_succ_self i),unit_pos i]

theorem early_all (i : ℕ) : 1 < left (i+1) + right i := by
  rw [(raw (i+1)).1, (raw i).2]
  linarith [early (i+1) i (Nat.lt_succ_self i),unit_pos (i+1)]

#print axioms raw
#print axioms raw_alignment
#print axioms shadow
#print axioms late_all
#print axioms early_all
open Topology

/-- The exceptional first term has no effect on the ordinary real limit. -/
theorem exception_limit :
    Tendsto (fun n : ℕ => (N n : ℝ) + (E (if n = 0 then 1 else n) : ℝ))
      atTop (𝓝 1) := by
  apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
  apply (eventually_gt_atTop 0).mono
  intro n hn
  simp only [if_neg hn.ne']
  exact_mod_cast (complement n).symm

/-- The contrast can also be stated entirely on the two raw digit sequences. -/
theorem title_from_digits :
    (∀ n, left n < 1 ∧ 0 < right n ∧ left n + right n = 1) ∧
    (StopBridge.liftQ left ≠ 1 ∧ StopBridge.liftQ left + StopBridge.liftQ right = 1) ∧
    Tendsto (fun n => (left n : ℝ)) atTop (𝓝 1) := by
  refine ⟨?_, ⟨shadow.1.ne, shadow.2.1⟩, ?_⟩
  · intro n
    rw [(raw n).1, (raw n).2]
    exact ⟨strict n, unit_pos n, complement n⟩
  · rw [show left = N from funext fun n => (raw n).1]
    exact real_limits.1

#print axioms exception_limit
#print axioms title_from_digits
end ReadoutAudit
