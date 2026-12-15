import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

theorem reverse_triangle_exercise (x y : ℝ) :
    |(|x| - |y|)| ≤ |x - y| := by
  -- 由三角不等式得到第一个上界
  have h₁ : |x| ≤ |x - y| + |y| := by
    calc
      |x| = |(x - y) + y| := by rw [sub_add_cancel]
      _ ≤ |x - y| + |y| := abs_add_le (x - y) y

  -- 交换 x、y，得到另一个上界
  have h₂ : |y| ≤ |x - y| + |x| := by
    calc
      |y| = |(y - x) + x| := by rw [sub_add_cancel]
      _ ≤ |y - x| + |x| := abs_add_le (y - x) x
      _ = |x - y| + |x| := by rw [abs_sub_comm y x]

  -- 将绝对值不等式拆成下界和上界
  apply abs_le.mpr
  constructor
  · linarith
  · linarith
