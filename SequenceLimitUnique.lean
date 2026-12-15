import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- 数列收敛的 ε–N 定义
def SeqConverges (u : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, |u n - a| < ε

-- 收敛数列极限的唯一性
theorem seq_limit_unique_exercise
    (u : ℕ → ℝ) (a b : ℝ)
    (ha : SeqConverges u a)
    (hb : SeqConverges u b) :
    a = b := by
  -- 反证：假设 a ≠ b
  by_contra hab

  -- 取 ε = |a - b| / 2 > 0
  have hd : 0 < |a - b| :=
    abs_pos.mpr (sub_ne_zero.mpr hab)
  have heps : 0 < |a - b| / 2 := by
    linarith

  -- 分别使用两个收敛假设
  obtain ⟨Na, hNa⟩ := ha (|a - b| / 2) heps
  obtain ⟨Nb, hNb⟩ := hb (|a - b| / 2) heps

  -- 取两个下标的最大值
  let N : ℕ := max Na Nb

  have h₁ : |u N - a| < |a - b| / 2 :=
    hNa N (le_max_left Na Nb)

  have h₂ : |u N - b| < |a - b| / 2 :=
    hNb N (le_max_right Na Nb)

  -- 使用三角不等式估计 |a - b|
  have htri : |a - b| ≤ |u N - a| + |u N - b| := by
    calc
      |a - b| = |(a - u N) + (u N - b)| := by
        congr 1
        ring
      _ ≤ |a - u N| + |u N - b| := abs_add_le _ _
      _ = |u N - a| + |u N - b| := by
        rw [abs_sub_comm a (u N)]

  -- 两项之和严格小于 |a - b|，得到矛盾
  linarith
