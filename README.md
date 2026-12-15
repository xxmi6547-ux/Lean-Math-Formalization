# Lean Math Formalization | 数学定理形式化学习记录

本仓库记录数学专业本科阶段自学 Lean 4 的练习，围绕数学分析、初等数论、线性代数、概率论与组合数学中的经典命题，尝试将传统数学表述与证明过程转化为 Lean 代码。项目以学习和理解为目的，并非原创定理或正式研究成果。

This repository collects undergraduate learning exercises in Lean 4 and Mathlib, with a focus on translating familiar mathematical statements and proofs into formal code. It is a learning portfolio rather than an original research project.

## 学习内容 / Topics

| 代码文件 | 学习主题 |
| --- | --- |
| [SequenceLimitUnique.lean](SequenceLimitUnique.lean) | 数列极限唯一性 / Uniqueness of sequence limits |
| [SequenceSign.lean](SequenceSign.lean) | 正极限下收敛数列的最终正性 / Eventual positivity |
| [ReverseTriangle.lean](ReverseTriangle.lean) | 实数绝对值的反三角不等式 / Reverse triangle inequality |
| [EuclidPrimes.lean](EuclidPrimes.lean) | 素数无穷性 / Infinitude of primes |
| [ChebyshevTwoCases.lean](ChebyshevTwoCases.lean) | 切比雪夫不等式（测度论及离散情形） / Chebyshev's inequality |
| [InclusionExclusion.lean](InclusionExclusion.lean) | 有限集合的容斥原理 / Inclusion–exclusion |
| [Gershgorin.lean](Gershgorin.lean) | 盖尔圆盘定理及严格对角占优矩阵的非奇异性 / Gershgorin's theorem and nonsingularity |

部分练习使用 Mathlib 已有的定理及证明策略；欧几里得定理练习使用 Lean 核心库。代码中的中文注释用于理解定义、证明步骤及战术的作用。

## AI 辅助说明 / AI Assistance

本仓库中的形式化证明代码均借助生成式 AI 工具辅助编写，主要用于学习 Lean 4 的基本语法、证明策略以及数学定理的形式化表达。项目旨在探索数学与计算机辅助证明的结合，并记录个人学习过程。

All formal proof code in this repository was developed with the assistance of generative AI. The project focuses on learning Lean 4 syntax, proof tactics, and mathematical formalization, while documenting personal learning progress.

## 环境与检查 / Environment and checking

项目保留原有的 `lean-toolchain`、`lakefile.toml` 与 `lake-manifest.json`。原项目配置指定 Lean 4.35.0 及对应的 Mathlib 版本。

安装 Lean（可使用 VS Code 的 Lean 4 扩展）后，在仓库根目录准备依赖：

```sh
lake update
lake exe cache get
```

可逐个检查练习文件，例如：

```sh
lake env lean SequenceLimitUnique.lean
lake env lean EuclidPrimes.lean
lake env lean ChebyshevTwoCases.lean
```

其余练习同样可使用 `lake env lean 文件名.lean` 检查。练习文件彼此独立（部分文件使用相同的定义名），因此无需将这些文件同时导入一个模块。原始 Lake 示例入口由 `Main.lean` 和 `ProbabilityDemo/` 保留；仅执行 `lake build` 并不代表所有练习都已经验证。

## 当前状态 / Status

该仓库保留现阶段学习代码。整理时进行了文件内容与结构的静态检查，但尚未在指定版本的 Lean 环境中完成逐个文件的重新编译，因此不将这些练习标记为已全部通过形式化验证。后续将继续检查代码、补充学习记录，并完善对证明过程的理解。

参考学习资源：

- [Lean 4](https://lean-lang.org/)
- [Mathlib](https://github.com/leanprover-community/mathlib4)
- [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/)
