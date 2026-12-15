/-
  欧几里得定理：素数有无穷多个
  形式化表述：对任意自然数 n，都存在比 n 大的素数。

  只依赖 Lean 4 核心库（不引入 Mathlib）。
  证明思路：取 n! + 1 的任一素因数 p。
    若 p ≤ n，则 p ∣ n!，而 p ∣ n! + 1，故 p ∣ 1，与 p ≥ 2 矛盾。
    因此 p > n。

  本文件是 Euclid.lean 的逐行注释版，逻辑与前者完全一致。
-/
import Init -- 引入 Lean 4 最小核心库，提供 Nat、基础逻辑以及 omega、decide 等战术

namespace Euclid -- 开启命名空间，使内部定义的全名为 Euclid.Prime、Euclid.fact 等，避免重名冲突

/-! ## 一、定义 -/ -- 模块文档注释：这是“定义”章节的标题

/-- 素数：`n ≥ 2`，且 `n` 的正因数只有 1 和 n 本身。 -/ -- 文档注释，绑定到下面的 Prime 定义，鼠标悬停时显示
def Prime (n : Nat) : Prop := -- 定义谓词 Prime：接收自然数 n，返回命题 Prop
  2 ≤ n ∧ ∀ m, m ∣ n → m = 1 ∨ m = n -- 命题内容：n ≥ 2，且任意 m 若整除 n，则 m 只能等于 1 或 n

/-- 阶乘：`fact 5 = 5 × 4 × 3 × 2 × 1`。 -/ -- 文档注释，绑定到下面的 fact 定义
def fact : Nat → Nat -- 定义阶乘函数，类型为“自然数到自然数”的函数
  | 0 => 1 -- 第一个方程：fact 0 = 1
  | n + 1 => (n + 1) * fact n -- 第二个方程：n+1 是后继模式，fact (n+1) = (n+1) * fact n

/-! ## 二、基本引理 -/ -- 模块文档注释：这是“基本引理”章节的标题

/-- 阶乘恒为正。 -/ -- 文档注释：说明 fact_pos 要证什么
theorem fact_pos (n : Nat) : 0 < fact n := by -- 定理：对任意自然数 n，fact n > 0；by 进入战术证明模式
  induction n with -- 对 n 做结构归纳，分为 zero 和 succ 两种情形
  | zero => decide -- 基础情形 n=0：目标化为 0 < fact 0 = 0 < 1，decide 通过计算判定为真
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih -- 归纳情形：ih : fact k > 0；0<k+1 且 0<fact k，Nat.mul_pos 得乘积为正

/-- 若 `0 < m ≤ n`，则 `m` 整除 `n!`。 -/ -- 文档注释：说明 dvd_fact 要证什么
theorem dvd_fact (n : Nat) : ∀ m, 0 < m → m ≤ n → m ∣ fact n := by -- 定理：对所有 m，若 m>0 且 m≤n，则 m 整除 fact n
  induction n with -- 对 n 做结构归纳
  | zero => -- 基础情形 n = 0
    intro m hm hle -- 引入 m 以及前提 hm : 0 < m、hle : m ≤ 0
    omega -- 前提 0<m 与 m≤0 矛盾，omega 从矛盾前提直接关闭目标
  | succ k ih => -- 归纳情形 n = k+1，ih : 对所有 m，若 0<m 且 m≤k，则 m ∣ fact k
    intro m hm hle -- 引入 m 以及前提 hm : 0 < m、hle : m ≤ k+1
    by_cases hlt : m < k + 1 -- 对命题 m < k+1 分情况讨论
    · -- 情形一：m < k+1
      have hle' : m ≤ k := by omega -- 由 m < k+1 用 omega 推出 m ≤ k
      exact Nat.dvd_trans (ih m hm hle') (Nat.dvd_mul_left (fact k) (k + 1)) -- 整除传递：m ∣ fact k 且 fact k ∣ (k+1)*fact k，故 m ∣ fact (k+1)
    · -- 情形二：¬(m < k+1)
      have heq : m = k + 1 := by omega -- 结合 hle : m ≤ k+1 和 ¬(m < k+1)，omega 推出 m = k+1
      subst m -- 用等式 m = k+1 替换并消去变量 m
      exact Nat.dvd_mul_right (k + 1) (fact k) -- 目标变为 (k+1) ∣ fact (k+1) = (k+1)*fact k，正是 Nat.dvd_mul_right

/-- 每个 `n ≥ 2` 都有素因数。用强归纳法：n 是素数则取自身，否则取真因数。 -/ -- 文档注释：说明本定理的证明策略
theorem exists_prime_dvd (n : Nat) : 2 ≤ n → ∃ p, Prime p ∧ p ∣ n := -- 定理：若 n ≥ 2，则存在素数 p 使得 p 整除 n
  Nat.strongRecOn (motive := fun n => 2 ≤ n → ∃ p, Prime p ∧ p ∣ n) n -- 对 n 使用强归纳递归子；motive 显式给出要证的命题族
    (fun n ih hn => by -- 归纳步：n 为当前数，ih 为“所有更小的数都满足结论”，hn : 2 ≤ n
      by_cases hp : Prime n -- 分 n 是否为素数
      · -- 情形一：n 本身是素数
        exact ⟨n, hp, Nat.dvd_refl n⟩ -- 取见证 p = n；hp 证明素数，Nat.dvd_refl n 证明 n ∣ n
      · -- 情形二：n 不是素数，需要找一个真因数
        have hfac : ∃ m, m ∣ n ∧ m ≠ 1 ∧ m ≠ n := by -- 断言：存在 n 的真因数 m
          apply Classical.byContradiction -- 反证法：假设不存在这样的 m，推出矛盾
          intro h -- h : 不存在真因数，即 h : ¬∃ m, m ∣ n ∧ m ≠ 1 ∧ m ≠ n
          apply hp -- hp : ¬Prime n 即 Prime n → False；当前目标是 False，apply hp 把目标变成 Prime n
          refine ⟨hn, ?_⟩ -- 证明 Prime n：Prime n 展开为 2≤n ∧ ∀m,...，第一部分由 hn 提供
          intro m hm -- 目标为 m = 1 ∨ m = n，hm : m ∣ n
          apply Classical.byContradiction -- 再反证：假设 m 既不等于 1 也不等于 n
          intro hne -- hne : ¬(m = 1 ∨ m = n)
          have h1 : m ≠ 1 := fun e => hne (Or.inl e) -- 若 m=1，则 Or.inl e 给出 m=1∨m=n，与 hne 矛盾，故 m≠1
          have h2 : m ≠ n := fun e => hne (Or.inr e) -- 若 m=n，则 Or.inr e 给出 m=1∨m=n，与 hne 矛盾，故 m≠n
          exact h ⟨m, hm, h1, h2⟩ -- 把 m 及其三条性质打包成存在命题喂给 h，得到 False
        obtain ⟨m, hmdvd, _, hmn⟩ := hfac -- 拆开存在量词：hmdvd : m ∣ n，hmn : m ≠ n，第三个分量（m≠1）用 _ 丢弃
        have hnpos : 0 < n := by omega -- 由 hn : 2 ≤ n 推出 n > 0
        have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmdvd hnpos -- 正数的因数必为正，故 m > 0
        have hmge : 2 ≤ m := by omega -- 由 m > 0 且 m ≠ 1 推出 m ≥ 2
        have hmlt : m < n := by -- 证明 m < n
          have := Nat.le_of_dvd hnpos hmdvd -- 由 m ∣ n 且 n > 0 得 m ≤ n
          omega -- 再结合 hmn : m ≠ n 推出严格不等式 m < n
        obtain ⟨p, hp', hpdvd⟩ := ih m hmlt hmge -- 对更小的 m 使用归纳假设，得到素数 p 且 p ∣ m
        exact ⟨p, hp', Nat.dvd_trans hpdvd hmdvd⟩) -- p ∣ m 且 m ∣ n，由传递性得 p ∣ n

/-! ## 三、主定理 -/ -- 模块文档注释：这是“主定理”章节的标题

/-- 欧几里得定理：对任意 `n`，存在比 `n` 大的素数。 -/ -- 文档注释：说明 exists_prime_gt 的内容
theorem exists_prime_gt (n : Nat) : ∃ p, n < p ∧ Prime p := by -- 定理：对任意 n，存在素数 p 且 n < p
  -- n! + 1 ≥ 2，故它有素因数 p -- 注释：接下来的思路
  have hN : 2 ≤ fact n + 1 := by -- 先证明 fact n + 1 ≥ 2
    have := fact_pos n -- 匿名假设 this : 0 < fact n
    omega -- 由 fact n > 0 推出 fact n + 1 ≥ 2
  obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd (fact n + 1) hN -- 对 fact n + 1 使用上一节的定理，得到素数 p 且 p ∣ fact n + 1
  refine ⟨p, ?_, hp⟩ -- 目标 ∃p, n<p ∧ Prime p：见证取 p，Prime p 由 hp 提供，n < p 留作洞 ?_ 稍后证明
  -- 反证：若 p ≤ n，则 p ∣ n! -- 注释：以下开始反证 n < p
  apply Classical.byContradiction -- 使用经典反证法证明 n < p
  intro hcon -- hcon : ¬(n < p)
  have hple : p ≤ n := Nat.le_of_not_lt hcon -- 由 ¬(n < p) 推出 p ≤ n
  have hp2 : 2 ≤ p := hp.1 -- Prime p 是合取命题，.1 取出第一部分 2 ≤ p
  have hpneg : 0 < p := by omega -- 由 2 ≤ p 推出 p > 0
  have hpdvd_fact : p ∣ fact n := dvd_fact n p hpneg hple -- 把 dvd_fact 用于 n、p：p>0 且 p≤n，故 p ∣ fact n
  -- p 同时整除 n! 与 n!+1，于是整除它们的差 1 -- 注释：关键的整除论证
  have hp1 : p ∣ 1 := (Nat.dvd_add_iff_right hpdvd_fact).mpr hpdvd -- 因 p ∣ fact n，且 p ∣ fact n+1，故 p ∣ 1；.mpr 取所需方向
  have hp_eq_one : p = 1 := Nat.dvd_one.mp hp1 -- 1 的因数只能是 1，故 p = 1
  omega -- 2 ≤ p 与 p = 1 矛盾，关闭反证目标

/-- 等价的无穷性表述。 -/ -- 文档注释：说明这是一个等价写法
theorem infinite_primes : ∀ n, ∃ p, n < p ∧ Prime p := exists_prime_gt -- 直接复用 exists_prime_gt；∀ n 与依赖函数类型定义相同

/-! ## 四、自检 -/ -- 模块文档注释：这是“自检”章节的标题

-- 前几个素数确实满足这个定义 -- 注释：检查 2 是素数
example : Prime 2 := by -- example 是匿名定理，仅用于验证，不产生名字
  constructor -- Prime 是合取命题，constructor 把它拆成两个子目标
  · decide -- 第一个子目标 2 ≤ 2 可直接计算，decide 判定为真
  · intro m hm -- 第二个子目标：任意 m 若 hm : m ∣ 2，则 m = 1 ∨ m = 2
    have hpos : 0 < m := Nat.pos_of_dvd_of_pos hm (by decide) -- 由 m ∣ 2 和 2 > 0 推出 m > 0
    have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hm -- 由 2 > 0 和 m ∣ 2 推出 m ≤ 2
    omega -- 由 0 < m ≤ 2 推出 m = 1 或 m = 2，正好是目标

-- 4 不是素数 -- 注释：检查 4 不满足素数定义
example : ¬ Prime 4 := by -- example 验证 4 不是素数
  intro h -- 假设 h : Prime 4，目标是 False
  have hdvd : 2 ∣ 4 := ⟨2, by decide⟩ -- 提供整除见证：4 = 2 * 2，故 2 ∣ 4
  have := h.2 2 hdvd -- h.2 是“任意因数都是 1 或 4”；施用于 2 得到 2 = 1 ∨ 2 = 4
  omega -- 2 = 1 和 2 = 4 都不可能，omega 关闭目标

-- 结论只依赖 Lean 的三条标准公理，没有 sorry -- 注释：检查证明的完整性
#print axioms exists_prime_gt -- 命令：打印该定理依赖的公理；预期为 propext、Classical.choice、Quot.sound

end Euclid -- 结束命名空间，与开头的 namespace Euclid 配对
