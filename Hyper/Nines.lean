import Hyper.ClassicalChecks
import Hyper.Unified

/-!
The dots in the title denote a family of stops.  Both inputs start
as digit words.  Their readouts, frames, limits and ultrapowers have
different types.  All indexing starts at tick 0 (one fractional place).
-/
namespace DNT.Nines
open Filter Topology Hyperreal StopTail Unified Online
open ClassicalChecks

/-- Decode n+1 copies of 9. -/
def N (n : ℕ) : ℚ := nines (n+1)

/-- Stop after n zeros and flush a single digit 1. -/
def E (n : ℕ) : ℚ := digit 1 n

theorem unit_formula (n : ℕ) : E n = 1 / 10^(n+1) := by
  rw [E, digit_formula]
  rfl

theorem unit_pos (n : ℕ) : 0 < E n := by
  rw [unit_formula]
  positivity

theorem complement (n : ℕ) : N n + E n = 1 := by
  change nines (n+1) + digit 1 n = 1
  rw [← remainder, add_sub_cancel]

theorem strict (n : ℕ) : N n < 1 := below_one (n+1)

/-- Equality of numerical trajectories is function equality. -/
theorem dynamic :
    N ≠ (fun _ => 1) ∧ E ≠ (fun _ => 0) ∧ N + E = (fun _ => 1) := by
  exact ⟨fun h => (strict 0).ne (congrFun h 0),
    fun h => (unit_pos 0).ne' (congrFun h 0), funext complement⟩

theorem unit_decreases : StrictAnti E := by
  intro i j h
  rw [unit_formula, unit_formula]
  exact one_div_lt_one_div_of_lt (by positivity)
    (pow_right_strictMono (by norm_num : (1:ℚ) < 10) (Nat.succ_lt_succ h))

/-- A cross-stop sum compares two already decoded rationals. -/
theorem alignment (i j : ℕ) : N i + E j = 1 ↔ i = j := by
  rw [← complement i, add_right_inj]
  exact unit_decreases.injective.eq_iff.trans eq_comm

theorem clocks (f g : ℕ → ℕ) :
    (∀ n, N (f n) + E (g n) = 1) ↔ f = g := by
  simp only [alignment, funext_iff]

theorem next_unit (i : ℕ) : E (i+1) = E i / 10 := by
  rw [unit_formula, unit_formula, pow_succ (10:ℚ) (i+1), div_div]

/-- Measured against the exact missing unit, the gap is sharp in either direction. -/
theorem late (i j : ℕ) (h : i < j) :
    (9/10) * E i ≤ 1 - (N i + E j) := by
  have h' := unit_decreases.antitone (show i+1 ≤ j from h)
  rw [next_unit] at h'
  linarith [complement i]

theorem early (i j : ℕ) (h : j < i) :
    9 * E i ≤ N i + E j - 1 := by
  have h' := unit_decreases.antitone (show j+1 ≤ i from h)
  rw [next_unit] at h'
  linarith [complement i]

theorem sharp (i : ℕ) :
    1 - (N i + E (i+1)) = (9/10) * E i ∧
    N (i+1) + E i - 1 = 9 * E (i+1) := by
  have a := complement (i+1)
  constructor <;> linarith [next_unit i, complement i]

theorem unique_correction (c : ℕ → ℚ) :
    N + c = (fun _ => 1) ↔ c = E := by
  rw [← dynamic.2.2, add_right_inj]

/-- Three realizations in the existing signed, width-preserving machine. -/
def X : Number := ⟨⟨1,-1/10,1⟩, ⟨-1, by norm_num⟩⟩
def Y : Number := input [] [1]
def Z : Number := merge X Y 1

theorem state : Z = input [1] [0] ∧ Z ≠ input [1] [] := by
  constructor
  · rfl
  · intro h
    have w := congrArg (fun a : Number => a.gen.width) h
    exact absurd (show (1:ℕ) = 0 from w) (by decide)

theorem immediate :
    WaitTime.waitFor X.gen = 0 ∧ WaitTime.waitFor Y.gen = 0 ∧
    WaitTime.waitFor Z.gen = 0 := by
  refine ⟨?_,?_,?_⟩ <;> apply Nat.eq_zero_of_le_zero <;> apply WaitTime.minimal
  · change -(10:ℚ)^0 < -1/10 ∧ (-1:ℚ)/10 < 10^0
    norm_num
  · norm_num [Y, input, Signed.lift, Carry.source, Whole.initial, value,
      show (1 : Fin 10).val = 1 from rfl]
  · rw [state.1]
    norm_num [input, Signed.lift, Carry.source, Whole.initial, value]

theorem prefixes (n : ℕ) :
    emitted X.gen n = some ⟨false,0,List.replicate n 9⟩ ∧
    emitted Y.gen n = some ⟨false,0,List.replicate n 0⟩ ∧
    emitted Z.gen n = some ⟨false,1,List.replicate n 0⟩ := by
  simp only [emitted, immediate.1, immediate.2.1, immediate.2.2,
    Nat.not_lt_zero, if_false, Nat.sub_zero]
  rw [state.1]
  norm_num [pack, orient, Layout.bit, Signed.readAt, X, Y, input, Signed.lift,
    Carry.source, Whole.initial, value, show (1 : Fin 10).val = 1 from rfl]

theorem suffixes : suffix X.gen = [9] ∧ suffix Y.gen = [1] ∧ suffix Z.gen = [0] := by
  simp only [suffix, immediate.1, immediate.2.1, immediate.2.2]
  rw [state.1]
  norm_num [Layout.tail, orient, Signed.readAt, X, Y, input, Signed.lift,
    Carry.source, Whole.initial, value, show (1 : Fin 10).val = 1 from rfl]
  decide

theorem frames (n : ℕ) :
    finish X n = ⟨false,0,List.replicate (n+1) 9⟩ ∧
    finish Y n = ⟨false,0,List.replicate n 0 ++ [1]⟩ ∧
    finish Z n = ⟨false,1,List.replicate (n+1) 0⟩ := by
  obtain ⟨a,b,c⟩ := prefixes n
  unfold finish
  rw [Online.flush _ _ _ a, Online.flush _ _ _ b, Online.flush _ _ _ c,
    suffixes.1, suffixes.2.1, suffixes.2.2, List.replicate_add, List.replicate_add]
  exact ⟨rfl,rfl,rfl⟩

theorem readings (n : ℕ) :
    atTick X n = N n ∧ atTick Y n = E n ∧ atTick Z n = 1 := by
  have a : atTick X n = N n := by
    rw [atTick, (frames n).1]
    simp [parse, Layout.frac, N, nines, Whole.initial, value]
  have b : atTick Y n = E n := original [] [1] n
  refine ⟨a,b,?_⟩
  simp [Z,online_sum,a,b,complement]

theorem real_limits :
    Tendsto (fun n => (N n : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => (E n : ℝ)) atTop (𝓝 0) := by
  have a : Tendsto (fun n => (N n : ℝ)) atTop (𝓝 1) :=
    limit_nines.comp (tendsto_add_atTop_nat 1)
  have e (n : ℕ) : (E n : ℝ) = 1 - (N n : ℝ) := by
    exact_mod_cast (show E n = 1 - N n by linarith [complement n])
  refine ⟨a,?_⟩
  simp only [e]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub a

theorem late_limit : Tendsto (fun n => (N n : ℝ) + (E (n+1) : ℝ)) atTop (𝓝 1) := by
  simpa [Function.comp_def] using
    real_limits.1.add (real_limits.2.comp (tendsto_add_atTop_nat 1))

theorem lift_readings :
    hyper X = StopBridge.liftQ N ∧ hyper Y = StopBridge.liftQ E := by
  exact ⟨congrArg StopBridge.liftQ (funext fun n => (readings n).1),
    congrArg StopBridge.liftQ (funext fun n => (readings n).2.1)⟩

theorem hyper_sum : hyper X + hyper Y = 1 := by
  rw [← hyper_add]
  change hyper Z = 1
  unfold hyper
  rw [show atTick Z = (fun _ => 1) from funext fun n => (readings n).2.2]
  simp only [StopBridge.liftQ, Rat.cast_one]
  rfl

theorem hyper_result :
    hyper X < 1 ∧ hyper X ≠ 1 ∧ 0 < hyper Y ∧ Infinitesimal (hyper Y) ∧
    hyper X + hyper Y = 1 ∧ st (hyper X) = 1 ∧ st (hyper Y) = 0 := by
  have p : 0 < hyper Y := by
    rw [lift_readings.2]
    apply Germ.coe_pos.mpr
    apply Eventually.of_forall
    intro n
    exact_mod_cast unit_pos n
  have lt : hyper X < 1 := by linarith [hyper_sum]
  refine ⟨lt,lt.ne,p,?_,hyper_sum,?_,?_⟩
  · rw [lift_readings.2]
    exact infinitesimal_of_tendsto_zero real_limits.2
  · rw [lift_readings.1]
    exact (isSt_of_tendsto real_limits.1).st_eq
  · rw [lift_readings.2]
    exact (isSt_of_tendsto real_limits.2).st_eq

/-- The ultrapower observes equality on a filter-large set of indices. -/
theorem hyper_clocks (f g : ℕ → ℕ) :
    StopBridge.liftQ (N ∘ f) + StopBridge.liftQ (E ∘ g) = 1 ↔
    f =ᶠ[hyperfilter ℕ] g := by
  rw [← StopBridge.lift_add]
  change (ofSeq fun n => ((N (f n) + E (g n) : ℚ) : ℝ)) = ofSeq (fun _ => 1) ↔ _
  unfold ofSeq
  rw [Germ.coe_eq]
  apply eventually_congr
  apply Eventually.of_forall
  intro n
  change ((N (f n) + E (g n) : ℚ) : ℝ) = 1 ↔ f n = g n
  exact_mod_cast alignment (f n) (g n)

theorem first_exception :
    (fun n : ℕ => n) ≠ (fun n => if n = 0 then 1 else n) ∧
    StopBridge.liftQ (N ∘ (fun n => n)) +
      StopBridge.liftQ (E ∘ (fun n => if n = 0 then 1 else n)) = 1 := by
  constructor
  · intro h
    exact absurd (show (0:ℕ) = 1 by simpa using congrFun h 0) (by decide)
  · apply (hyper_clocks _ _).mpr
    apply Nat.hyperfilter_le_atTop
    exact (eventually_gt_atTop 0).mono fun n hn => (if_neg hn.ne').symm

theorem hyper_late_ne :
    StopBridge.liftQ N + StopBridge.liftQ (fun n => E (n+1)) ≠ 1 := by
  intro h
  have t := (hyper_clocks id (fun n => n+1)).mp h
  obtain ⟨n,hn⟩ := t.exists
  exact Nat.ne_of_lt (Nat.lt_succ_self n) hn

/-- The two conclusions of the paper, with a separate real limit. -/
theorem title :
    (N ≠ (fun _ => 1) ∧ N + E = (fun _ => 1)) ∧
    (hyper X ≠ 1 ∧ hyper X + hyper Y = 1 ∧ 0 < hyper Y ∧ Infinitesimal (hyper Y)) ∧
    Tendsto (fun n => (N n : ℝ)) atTop (𝓝 1) :=
  ⟨⟨dynamic.1, dynamic.2.2⟩,
    ⟨hyper_result.2.1, hyper_sum, hyper_result.2.2.1, hyper_result.2.2.2.1⟩,
    real_limits.1⟩

#print axioms unit_formula
#print axioms unit_pos
#print axioms complement
#print axioms strict
#print axioms dynamic
#print axioms unit_decreases
#print axioms alignment
#print axioms clocks
#print axioms next_unit
#print axioms late
#print axioms early
#print axioms sharp
#print axioms unique_correction
#print axioms state
#print axioms immediate
#print axioms prefixes
#print axioms suffixes
#print axioms frames
#print axioms readings
#print axioms real_limits
#print axioms late_limit
#print axioms lift_readings
#print axioms hyper_sum
#print axioms hyper_result
#print axioms hyper_clocks
#print axioms first_exception
#print axioms hyper_late_ne
#print axioms title
end DNT.Nines
