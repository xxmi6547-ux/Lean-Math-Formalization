import Mathlib -- 导入数学库，包括实数理论和 linarith 策略。

-- 数列收敛的 ε–N 定义
def SeqConverges (u : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, |u n - a| < ε

-- 收敛数列的保号性
theorem eventually_positive_exercise
    (u : ℕ → ℝ) (a : ℝ)
    (hu : SeqConverges u a)
    (ha : 0 < a) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < u n := by
  -- 取 ε = a / 2 > 0，由收敛性得到 N
  obtain ⟨N, hN⟩ := hu (a / 2) (by linarith)

  -- 证明这个 N 满足要求
  refine ⟨N, ?_⟩
  intro n hn

  -- 当 n ≥ N 时，|u n - a| < a / 2
  have habs : |u n - a| < a / 2 := hN n hn

  -- 因此 -a / 2 < u n - a
  have hlower : -(a / 2) < u n - a :=
    (abs_lt.mp habs).1

  -- 结合 a > 0，得到 u n > 0
  linarith
