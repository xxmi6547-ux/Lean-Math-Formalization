import Mathlib

set_option linter.style.header false

/-!
# 两个有限集合的容斥原理

证明并集的元素个数等于两集合的元素个数之和减去交集的元素个数。
-/
--先引用一个已有的计数等式，再通过算术变形得到目标公式。
theorem inclusion_exclusion {α : Type*} [DecidableEq α]
--表示声明一个定理，名字叫 inclusion_exclusion。
--对于类型 α 中任意两个元素，Lean 都有办法判断它们是否相等。
    (A B : Finset α) :
    --表示 \(A\)、\(B\) 是两个有限集合，它们的元素类型都是 α。
    (A ∪ B).card = A.card + B.card - (A ∩ B).card := by
    --其中 .card 表示集合的元素个数，`:= by` 表示“下面开始给出证明”。
  have h := Finset.card_union_add_card_inter A B
  --have h := ... 的意思是：“得到一个结论，并把它命名为 h。”这里引用了 Mathlib 已经证明的定理，得到：
  --\[h:\quad |A\cup B|+|A\cap B|=|A|+|B|.\]
  omega
--omega 是 Lean 的自动算术证明策略。它利用 h，推出：两个有限集合的容斥原理



  -- 三个有限集合的容斥原理
theorem inclusion_exclusion_three {α : Type*} [DecidableEq α]
    (A B C : Finset α) :
    --A B C : Finset α：三个有限集合。
    (A ∪ B ∪ C).card
        + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card =
      A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  -- 先对 A、B 使用两个集合的计数公式
  have h₁ := Finset.card_union_add_card_inter A B
  -- 再对 A ∪ B、C 使用同一公式
  have h₂ := Finset.card_union_add_card_inter (A ∪ B) C
  -- 计算 (A ∩ C) ∪ (B ∩ C) 的元素个数
  have h₃ :=
    Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  -- 用集合分配律整理 h₂ 中的交集
  have h_union :
      (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
--ext x：证明两个集合相等，转为证明任意元素 \(x\) 属于左边当且仅当属于右边。
--simp only [...]：把集合的“属于交集、属于并集”翻译成逻辑中的“并且、或者”。
--tauto：自动完成逻辑推理。
  -- 整理 h₃ 中的三重交集
  have h_inter :
      (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [h_union] at h₂
  rw [h_inter] at h₃
  -- 综合三个计数等式完成证明
  omega
  --omega 根据 h₁、`h₂`、`h₃` 完成算术推理，得到目标。
--在纸上，可以理解为：将 \(h_1\) 与 \(h_2\) 相加，再减去 \(h_3\)。这样，中间出现的都会消去，剩下的正好就是三个集合的容斥公式。


open scoped BigOperators
--启用求和、求积等数学符号的写法。
--1. 准备求和符号
-- 任意 n 个有限集合的容斥原理
theorem inclusion_exclusion_general
    {α : Type*} [DecidableEq α]
    (n : ℕ) (A : Fin n → Finset α) :
    --- n : ℕ：集合的数量是自然数 \(n\)。
-- Fin n：包含 \(n\) 个下标，即 \(0,1,\ldots,n-1\)。
-- A : Fin n → Finset α：`A` 是一个函数，输入下标，输出对应的有限集合。
--例如，当 \(n=3\) 时，我们用 A 0、`A 1`、`A 2` 表示三个集合，相当于数学里的 \(A_0,A_1,A_2\)。
    ((Finset.univ.biUnion A).card : ℤ) =
    --可以从里向外读
    --Finset.univ	全部下标组成的有限集合
--.biUnion A	对这些下标对应的集合 A i 取并集
--.card	计算并集的元素个数
--: ℤ	把元素个数转成整数
      ∑ I : (Finset.univ : Finset (Fin n)).powerset.filter
          (fun I => I.Nonempty),
          -- 对全部非空下标子集求和。
        (-1 : ℤ) ^ (I.val.card + 1) *
        -- 确定每一项的正负号；I.val.card 是选中的下标数量，也就是这一项涉及多少个集合。
        -- (I.val.card + 1) 它决定容斥公式中的加减号：
        -- 所以，单个集合的大小相加，两两交集的大小相减，三重交集的大小再加回来，依次交替。
          ((I.val.inf' (Finset.mem_filter.mp I.property).2 A).card : ℤ) := by
          -- 6. 计算对应交集的大小
          -- 对下标子集 I 对应的所有集合取交集，然后计算交集的元素个数。
          -- 若 I.val 是{0，2}，对应的就是：|A_0∩A_2|
          -- I.val.inf' ... A：对所有 \(i\in I\) 的 A i 取交集。
          -- .card：求交集的元素个数。
          -- ℤ：转成整数。
          -- (Finset.mem_filter.mp I.property).2这里提供了 I 非空的证明
  -- 使用 Mathlib 已经证明的一般容斥原理
  exact Finset.inclusion_exclusion_card_biUnion
  -- Finset.inclusion_exclusion_card_biUnion 是 Mathlib 已经证明的一般容斥原理。
    (Finset.univ : Finset (Fin n)) A
    -- (Finset.univ : Finset (Fin n))：使用全部 \(n\) 个下标。
    -- A：使用这些下标对应的有限集合。
    -- exact 表示：“这个已有定理提供的证明，恰好就是当前目标需要的证明。”
