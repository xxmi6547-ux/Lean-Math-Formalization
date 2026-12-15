import Mathlib.Probability.Moments.Variance -- 导入方差、积分及所需的概率论工具。
open MeasureTheory ProbabilityTheory -- 允许省略测度论和概率论的名称空间前缀。
open scoped ENNReal -- 开启扩展非负实数的相关记号。
namespace ChebyshevTwoCases -- 为本文件建立独立名称空间，避免名称冲突。

theorem indicator_proof {Ω : Type*} [MeasurableSpace Ω] -- 样本空间 Ω 配备可测结构。
    (μ : Measure Ω) [IsProbabilityMeasure μ] -- μ 是概率测度，总概率为 1。
    (X : Ω → ℝ) (hXm : Measurable X) (hX : MemLp X 2 μ) -- X 可测且二阶可积。
    (ε : ℝ) (hε : 0 < ε) : -- ε 是严格正的偏差阈值。
    μ.real {ω | ε ≤ |X ω - ∫ t, X t ∂μ|} ≤ variance X μ / ε ^ 2 := by -- 声明切比雪夫不等式。
  classical -- 允许对样本点是否属于事件 A 作经典分类讨论。
  let m : ℝ := ∫ t, X t ∂μ -- 定义 m = E[X]。
  let A : Set Ω := {ω | ε ≤ |X ω - m|} -- 定义偏差事件 A。
  let I : Ω → ℝ := A.indicator (fun _ => 1) -- 定义指示函数 I：A 内为 1，A 外为 0。
  have hA : MeasurableSet A := by -- 先证明 A 是可测事件。
    change MeasurableSet {ω | ε ≤ |X ω - m|} -- 展开 A 的定义。
    simp only [← Real.norm_eq_abs] -- 将实数绝对值改写为范数，以使用可测性定理。
    exact measurableSet_le measurable_const (hXm.sub measurable_const).norm -- 常数、差和范数的可测性保证 A 可测。
  have hI : Integrable I μ := (integrable_const (1 : ℝ)).indicator hA -- 概率空间上，可测事件的指示函数可积。
  have hY : Integrable (fun ω => (X ω - m) ^ 2) μ := -- 证明平方偏差可积。
    (hX.sub (memLp_const m)).integrable_sq -- X 减常数仍在 L² 中，因此其平方可积。
  have hfirst (ω : Ω) : ε ^ 2 * I ω ≤ (X ω - m) ^ 2 * I ω := by -- ① 证明链式不等式的第一段。
    by_cases hω : ω ∈ A -- 分成 ω 属于 A 与不属于 A 两种情况。
    · have hsq : ε ^ 2 ≤ (X ω - m) ^ 2 := by -- 在 A 内，先证明偏差平方至少为 ε²。
        have h := (sq_le_sq₀ hε.le (abs_nonneg (X ω - m))).2 hω -- 对非负的 ε 和绝对偏差平方，保持大小关系。
        simpa only [sq_abs] using h -- 利用 |z|² = z²，去掉平方中的绝对值。
      simpa [I, Set.indicator_of_mem hω] using hsq -- A 内 I = 1，第一段不等式就是 hsq。
    · simp [I, Set.indicator_of_notMem hω] -- A 外 I = 0，两边都为 0。
  have hsecond (ω : Ω) : (X ω - m) ^ 2 * I ω ≤ (X ω - m) ^ 2 := by -- ② 证明链式不等式的第二段。
    by_cases hω : ω ∈ A -- 再按样本点是否属于 A 分类。
    · simp [I, Set.indicator_of_mem hω] -- A 内 I = 1，两边相等。
    · simpa [I, Set.indicator_of_notMem hω] using sq_nonneg (X ω - m) -- A 外左边为 0，右边是非负平方。
  have hpoint (ω : Ω) : ε ^ 2 * I ω ≤ (X ω - m) ^ 2 := -- 连接两段，得到两端之间的逐点不等式。
    (hfirst ω).trans (hsecond ω) -- 使用不等式传递性。
  have hmean := integral_mono (hI.const_mul (ε ^ 2)) hY hpoint -- ③ 对两端取期望，利用积分单调性。
  have hprob : (∫ ω, I ω ∂μ) = μ.real A := by -- ④ 证明 E[I_A] = P(A)。
    simpa only [I, smul_eq_mul, mul_one] using (integral_indicator_const (μ := μ) (1 : ℝ) hA) -- 应用可测事件指示函数的积分公式。
  rw [integral_const_mul, hprob] at hmean -- 把左侧 E[ε²I_A] 改写为 ε²P(A)。
  have hvar : (∫ ω, (X ω - m) ^ 2 ∂μ) = variance X μ := by -- 证明平方偏差的期望就是方差。
    exact (variance_eq_integral hX.aemeasurable).symm -- 将 Mathlib 的方差积分等式反向使用。
  rw [hvar] at hmean -- 把右侧改写为方差，得到 ε²P(A) ≤ Var(X)。
  apply (le_div_iff₀ (sq_pos_of_pos hε)).2 -- ⑤ 因为 ε² > 0，将除法目标转成等价的乘法目标。
  simpa only [mul_comm] using hmean -- 调整乘法顺序，使用 hmean 完成证明。
  theorem continuous_density -- 声明连续密度情形的切比雪夫不等式。
    (f : ℝ → ℝ) (_hf : Measurable f) (_hf0 : ∀ x, 0 ≤ f x) -- 密度函数可测且非负。
    [IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (f x)))] -- 密度生成总质量为 1 的概率测度。
    (h2 : MemLp (fun x : ℝ => x) 2 (volume.withDensity (fun x => ENNReal.ofReal (f x)))) -- 假设二阶矩有限。
    (ε : ℝ) (hε : 0 < ε) : -- 偏差阈值严格为正。
    let μ := volume.withDensity (fun x => ENNReal.ofReal (f x)) -- 定义密度对应的测度 dμ = f dx。
    μ.real {x | ε ≤ |x - ∫ t : ℝ, t ∂μ|} ≤ variance (fun x : ℝ => x) μ / ε ^ 2 := -- 声明目标，后面直接提供证明。
    indicator_proof _ (fun x : ℝ => x) measurable_id h2 ε hε -- 应用第一段已证明的定理。
theorem discrete_series -- 声明可数离散情形的切比雪夫不等式，有限取值也包含在内。
    (p x : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) -- p n 是概率，x n 是对应取值；所有概率非负。
    (hsum : Summable p) (_hnorm : ∑' n, p n = 1) -- 概率级数收敛，且总概率为 1。
    (_hmean : Summable (fun n => p n * x n)) -- 期望级数绝对收敛。
    (hvar : Summable (fun n => p n * (x n - ∑' k, p k * x k) ^ 2)) -- 方差级数收敛，保证方差有限。
    (ε : ℝ) (hε : 0 < ε) : -- 偏差阈值 ε 严格为正。
    (∑' n, if ε ≤ |x n - ∑' k, p k * x k| then p n else 0) -- 左侧：偏差事件中各项概率的总和。
      ≤ (∑' n, p n * (x n - ∑' k, p k * x k) ^ 2) / ε ^ 2 := by -- 右侧：方差除以 ε²。
  classical -- 允许判断每个编号是否属于偏差事件。
  let m : ℝ := ∑' k, p k * x k -- 定义期望 m。
  let A : Set ℕ := {n | ε ≤ |x n - m|} -- 定义偏差至少为 ε 的编号集合。
  have htail : Summable (A.indicator p) := hsum.indicator A -- A.indicator p 表示 p n 乘以事件指示函数，其级数仍收敛。
  have hpoint (n : ℕ) : ε ^ 2 * A.indicator p n ≤ p n * (x n - m) ^ 2 := by -- ① 证明每一项的加权不等式。
    by_cases hn : n ∈ A -- 按 n 是否属于偏差事件分类。
    · have hsq : ε ^ 2 ≤ (x n - m) ^ 2 := by -- 在 A 内，偏差平方至少是 ε²。
        have h := (sq_le_sq₀ hε.le (abs_nonneg (x n - m))).2 hn -- 对两个非负数平方，保持大小关系。
        simpa only [sq_abs] using h -- 利用 |z|² = z²，化为偏差平方。
      simpa [Set.indicator_of_mem hn, mul_comm] using mul_le_mul_of_nonneg_left hsq (hp n) -- 乘以非负概率 p n，并展开 A 内的指示函数。
    · simpa [Set.indicator_of_notMem hn] using mul_nonneg (hp n) (sq_nonneg (x n - m)) -- A 外左侧为 0，右侧为两个非负数之积。
  have hbound := Summable.tsum_le_tsum hpoint (htail.mul_left (ε ^ 2)) hvar -- ② 利用两侧级数的收敛性，对逐项不等式求和。
  rw [tsum_mul_left] at hbound -- ③ 将常数 ε² 从左侧级数中提出。
  apply (le_div_iff₀ (sq_pos_of_pos hε)).2 -- ④ 因为 ε² > 0，将除法目标转成等价的乘法目标。
  simpa only [Set.indicator, A, Set.mem_ofPred_eq, m, mul_comm] using hbound -- 展开事件、期望和指示函数的记号，完成证明。
end ChebyshevTwoCases -- 结束第一段开头建立的名称空间。
