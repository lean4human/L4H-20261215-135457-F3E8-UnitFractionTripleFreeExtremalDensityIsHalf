# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős Problem 302 on the half-density limit for sets avoiding unit-fraction triples

## Original statement

    For each positive integer $N$, let $f(N)$ be the maximum cardinality of a set $A\subseteq\{1,\ldots,N\}$ with no pairwise distinct $a,b,c\in A$ satisfying
    $$
    \frac{1}{a}=\frac{1}{b}+\frac{1}{c}.
    $$
    Is $f(N)=(\tfrac12+o(1))N$ as $N\to\infty$? Equivalently, does $f(N)/N$ tend to $\tfrac12$?

## Source or original work

    Paul Erdős and Ronald L. Graham, Old and New Problems and Results in Combinatorial Number Theory (1980), Unit Fractions, printed page 37. The half-density question with pairwise distinct denominators is stated explicitly in Thomas F. Bloom’s Erdős Problems index, problem 302.

## Definitions and assumptions

    The equation is taken in $\mathbb{Q}$. The three denominators are pairwise distinct elements of the same set, and the limit is taken along positive integers.

## Source attribution

Authors: Paul Erdős, Ronald L. Graham

Location: Erdős and Graham, Unit Fractions, printed page 37 (1980), first paragraph, historical density question. Bloom’s Erdős Problems index, problem 302, final question, supplies the precise half-density target and pairwise distinct denominators.

Stijn Cambie’s five-eighths construction answers the half-density question in the negative. Dmitry Khanukov uses Donald Della Pietra’s structured construction for problem 301 to prove an eventual lower bound strictly above five eighths. Wouter van Doorn gave an earlier upper bound. Khanukov’s later preliminary preprint improves the upper bound using K. Kitamura’s smooth-block recurrence and computer-checked finite certificates. The general extremal density remains open.

Previous manuscript commit: `26545ef72bdfe5727e2397f036659e1693297dc1`

## 中文题名

埃尔德什问题 302 中无单位分数三元解集合的半密度问题

## 中文题面

对每个正整数 $N$，令 $f(N)$ 为子集 $A\subseteq\{1,\ldots,N\}$ 的最大基数，其中 $A$ 不含满足下式的两两互异元素 $a,b,c$。
$$
\frac{1}{a}=\frac{1}{b}+\frac{1}{c}.
$$
当 $N\to\infty$ 时，是否有 $f(N)=(\tfrac12+o(1))N$？等价地，$f(N)/N$ 是否趋于 $\tfrac12$？

## 中文假设

等式在 $\mathbb{Q}$ 中理解。三个分母来自同一集合并且两两互异，极限沿正整数取。

## 中文来源说明

保罗·埃尔德什与罗纳德·L. 格雷厄姆，《组合数论中的新旧问题与结果》，1980 年，「单位分数」一节，印刷第 37 页。托马斯·F. 布卢姆编纂的 Erdős Problems 索引在第 302 题明确写出两两互异条件和半密度子问。

## Mathematical value

The target asks for a specific limit of the maximum cardinality over all admissible sets. A family of admissible sets whose densities eventually stay above one half by a fixed amount suffices for a disproof.

## 中文价值说明

该命题要求全部可行集合的最大基数满足一个具体的极限。若能构造一族可行集合，使其密度最终比二分之一大一个固定常数，即可否证。
