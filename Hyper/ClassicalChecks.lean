import Hyper.Whole

namespace DNT.ClassicalChecks
open StopTail Whole Filter Topology

-- 同一公共时钟，从第零拍启动。对象仅含固定整数和停止时追加的有限串。
structure Source where
  left : Word
  tail : Word

def atN (x : Source) (n : ℕ) := atStop x.left x.tail n
def addAt (x y : Source) (i j : ℕ) : Option ℚ :=
  if i = j then some (atN x i + atN y j) else none

theorem refuse (x y : Source) (i j : ℕ) (h : i ≠ j) :
    addAt x y i j = none := by simp [addAt,h]

theorem sync (x y : Source) (n : ℕ) :
    addAt x y n n = some (atN x n + atN y n) := by simp [addAt]

-- 同拍一次相等即可恢复整数值与尾串数值，但无法恢复原始字符宽度。
theorem recover (x y : Source) (n : ℕ) (h : atN x n = atN y n) :
    value x.left = value y.left ∧ initial [] x.tail = initial [] y.tail := by
  unfold atN at h
  have hx := integer_part x.left x.tail n
  have hy := integer_part y.left y.tail n
  have e : value x.left = value y.left := by
    rcases lt_trichotomy (value x.left) (value y.left) with hlt|he|hgt
    · have hh : (value x.left : ℚ) + 1 ≤ value y.left := by exact_mod_cast hlt
      linarith
    · exact he
    · have hh : (value y.left : ℚ) + 1 ≤ value x.left := by exact_mod_cast hgt
      linarith
  rw [split_at, split_at, e] at h
  exact ⟨e, (div_left_inj' (by positivity : (10 : ℚ)^n ≠ 0)).mp (add_left_cancel h)⟩

theorem one_sample (x y : Source) (n : ℕ) :
    atN x n = atN y n ↔ ∀ j, atN x j = atN y j := by
  constructor
  · intro h j
    obtain ⟨hi,hf⟩ := recover x y n h
    simp only [atN, split_at, hi, hf]
  · exact fun h => h n

def digit (d : Fin 10) (n : ℕ) := atStop [] [d] n

theorem digit_formula (d : Fin 10) (n : ℕ) :
    digit d n = (d.val : ℚ) / 10^(n+1) := by
  simp [digit, atStop, initial, digits, width, value]

theorem tenths (n : ℕ) : digit 1 n + digit 2 n = digit 3 n := by
  simp only [digit_formula, ← add_div]
  norm_num [show (1 : Fin 10).val = 1 from rfl, show (2 : Fin 10).val = 2 from rfl,
    show (3 : Fin 10).val = 3 from rfl]

theorem carry_loss :
    digit 3 0 + digit 7 0 = atStop [1] [] 0 ∧
    digit 3 1 + digit 7 1 ≠ atStop [1] [] 1 := by
  norm_num [digit_formula, split_at, initial, value, show (3 : Fin 10).val = 3 from rfl,
    show (7 : Fin 10).val = 7 from rfl, show (1 : Fin 10).val = 1 from rfl]

theorem fraction (n : ℕ) : digit 1 n / digit 3 n = 1/3 := by
  rw [digit_formula, digit_formula, div_div_div_cancel_right₀ (by positivity)]
  rfl

theorem pythagoras (n : ℕ) :
    (digit 3 n)^2 + (digit 4 n)^2 = (digit 5 n)^2 := by
  simp only [digit_formula, div_pow, ← add_div]
  congr 1

def nines (n : ℕ) : ℚ := initial [] (List.replicate n 9)

theorem nines_exact (n : ℕ) : nines n = 1 - 1 / 10^n := by
  have aux : (value (List.replicate n 9) : ℚ) = 10^n - 1 := by
    induction n with
    | zero => norm_num [value]
    | succ n ih =>
      simp [List.replicate_succ, value, show (9 : Fin 10).val = 9 from rfl, ih, pow_succ]
      ring
  simp only [nines, initial, value, Nat.cast_zero, zero_add, List.length_replicate, aux]
  rw [sub_div, div_self (by positivity)]

theorem remainder (n : ℕ) : 1 - nines (n+1) = digit 1 n := by
  rw [nines_exact, digit_formula, sub_sub_cancel]
  rfl

theorem below_one (n : ℕ) : nines n < 1 := by
  rw [nines_exact]
  exact sub_lt_self _ (by positivity)

theorem limit_nines : Tendsto (fun n => (nines n : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (10 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  simpa [nines_exact, Pi.inv_def, one_div] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub h.inv_tendsto_atTop

#eval [0,1,2,3].map fun n => (digit 3 n + digit 7 n, nines (n+1), digit 1 n)
#eval addAt ⟨[],[1]⟩ ⟨[],[2]⟩ 1 2


-- 任意相同分母下的勾股关系；不只检验 3,4,5。
theorem similar (a b c : Word)
    (h : initial [] a ^ 2 + initial [] b ^ 2 = initial [] c ^ 2) (n : ℕ) :
    atStop [] a n ^ 2 + atStop [] b n ^ 2 = atStop [] c n ^ 2 := by
  simp only [split_at, value, Nat.cast_zero, zero_add, div_pow, ← add_div, h]

-- 分数与比例：保证分母在每一拍非零。
theorem ratio (a b : Word) (hb : initial [] b ≠ 0) (n : ℕ) :
    atStop [] b n ≠ 0 ∧
    atStop [] a n / atStop [] b n = initial [] a / initial [] b := by
  simp only [split_at, value, Nat.cast_zero, zero_add]
  exact ⟨div_ne_zero hb (by positivity), by rw [div_div_div_cancel_right₀ (by positivity)]⟩

theorem distribute (x y z : Source) (n : ℕ) :
    (addAt y z n n).map (fun t => atN x n * t) =
    some (atN x n * atN y n + atN x n * atN z n) := by
  rw [sync]
  simp [mul_add]

-- 同拍一次相等不意味着完全相同的字符。
theorem width_example :
    (∀ n, atStop [] [1] n = atStop [] [1,0] n) ∧
    (∀ n, (result [1] n).length ≠ (result [1,0] n).length) := by
  constructor
  · apply (one_sample ⟨[],[1]⟩ ⟨[],[1,0]⟩ 0).mp
    norm_num [atN, at_zero, initial, value, show (1 : Fin 10).val = 1 from rfl]
  · intro n
    simp [width]
#print axioms refuse
#print axioms sync
#print axioms recover
#print axioms one_sample
#print axioms digit_formula
#print axioms tenths
#print axioms carry_loss
#print axioms fraction
#print axioms pythagoras
#print axioms nines_exact
#print axioms remainder
#print axioms below_one
#print axioms limit_nines
#print axioms similar
#print axioms ratio
#print axioms distribute
#print axioms width_example
end DNT.ClassicalChecks
