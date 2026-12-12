# Sharp thresholds for rank reversals in empirical pass@k

**Ziren TANG & OpenAI Codex** · Research note · 12 December 2026

[Read the three-page note](note.pdf) · [Lean proof index](Pass.lean) · [Exact audit tool](audit.py) · [Build status](https://github.com/TanSYr/pass-inversion/actions/workflows/verify.yml)

With eight candidate outputs per task, can models A and B switch places at **every** step from pass@1 to pass@8? On 164 tasks they cannot. From pass@4 to pass@8 they can. The limits are 255 and 163 tasks, respectively.

## Two sharp results

Each of $N$ equally weighted tasks has the same number $b$ of candidates per model. Each task's pool stays fixed across budgets. Use the [Chen et al. estimator, Eq. (1)](https://arxiv.org/pdf/2107.03374) without rounding. For a histogram $A_i$ of tasks with $i$ failures, define

$$
S_A(k)=1-\frac{\sum_{i=0}^{b}A_i\binom{i}{k}}{N\binom{b}{k}},
\qquad \Delta_k=S_B(k)-S_A(k).
$$

Choose $1\le s\le b$. We impose strict alternating signs on **all** budgets $s,s+1,\ldots,b$. Earlier budgets are unconstrained. Swap model names to choose either orientation.

* **Minimum task count.** Such a pair exists exactly when $N\ge\sum_{k=s}^b\binom{b}{k}$. For the whole curve this is $2^b-1$. [Lean theorem](Pass/Threshold.lean)
* **Largest common margin.** Over all positive task counts and all pairs of results, the maximum possible $\min_{s\le k\le b}(-1)^k\Delta_k$ is $1/W$, attained on $W$ tasks. [Lean upper bound and witness](Pass/TailMargin.lean)

$$
W=\sum_{k=s}^b\binom{b}{k}\sum_{j=s-1}^{k-1}\binom{k-1}{j}.
$$

For $s=1$ the bound is $2/(3^b-1)$. [A direct parity-contrast proof](Pass/Margin.lean) gives the same result. For $b=8$ at least one gap in a fully alternating curve is at most **0.03049 percentage points** in absolute value. Both thresholds concern combinatorial feasibility. They say nothing about the probability of observing a given pattern.

| Pool size | Reported budgets | Minimum tasks | Best common margin |
|---:|---:|---:|---:|
| 3 | 1–3 | 7 | 1/13 |
| 8 | 1–8 | 255 | 1/3280 |
| 8 | 4–8 | 163 | 1/1233 |
| 8 | 7–8 | 9 | 1/16 |
| 10 | 1–10 | 1023 | 1/29524 |

## Why there is a sharp cutoff

Set $D_k=N\binom{b}{k}\Delta_k$ and $h_i=A_i-B_i$. Each $D_k$ is an integer. The relation between generating polynomials is $D(z)=H(1+z)$. For a given tail of gaps this fixes

$$
h_i=\sum_{k=i}^b(-1)^{k-i}\binom{k}{i}D_k,\qquad i\ge s.
$$

The minimum size for those scaled integers is the larger of the positive and negative masses of the forced bins. Split them by sign and pad the two histograms separately in bin zero. For the alternating pattern $D_k=(-1)^kg_k$ with $g_k\ge0$, there is no cancellation within a bin. Pascal's rule makes the cost exactly

$$
\sum_{k=s}^b g_k\sum_{j=s-1}^{k-1}\binom{k-1}{j}.
$$

Taking every $g_k=1$ gives the minimum task count. Taking $g_k=\binom{b}{k}$ gives the optimal margin. If precisely one budget $k$ differs and every other budget ties, the minimum is $2^{k-1}$ tasks. [Inversion](Pass/Shift.lean) · [Full feasibility](Pass/Cost.lean) · [Isolated gaps](Pass/Alternation.lean) · [Rational score definition](Pass/Estimator.lean) · [Tail feasibility](Pass/Tail.lean) · [Alternating cost](Pass/Terminal.lean)

## Try it

Python 3.10+ works without external packages. These commands construct witnesses and check a proposed sequence of exact B-minus-A score gaps.

```sh
python3 audit.py threshold 8 --start 4
python3 audit.py margin 8
python3 audit.py audit 3 7 -- -1/21 1/21 -1/7
python3 audit.py audit 3 3 -- 0 0 1/3
```

In the first example, the two histograms ordered by failure count from 0 to 8 are

```text
A     0   0   0   0  126   0  36   0   1
B    70   0   0   0    0  84   0   9   0
```

The last command reports infeasibility even though each gap is separately on the allowed grid. The joint scaled vector requires four tasks.

The `audit` command takes the pool size, task count and exact fractions on consecutive budgets ending at $b$. The returned minimum refers to the **scaled integer gaps at that task count**. A different task count rescales fixed raw score differences. A witness realizes the differences only. Exact absolute scores would impose further conditions.

This analysis excludes separate resampling for each budget, extrapolation past the pool size, and unequal task weights. A common nondecreasing rounding rule preserves the direction of any strict comparison that survives rounding. Rounded decimals cannot generally be substituted for exact gaps in the integer test.

## Reproduce the verification

With Lean 4.19.0 via elan, run

```sh
lake exe cache get $(awk '/^import Mathlib[.]/{print $2}' Pass/*.lean | sort -u)
lake build
python3 check.py
```

The [build audit](Pass.lean) checks transitive axiom dependencies of 26 results, allowing only `propext`, `Classical.choice` and `Quot.sound`. The proofs cover all finite parameters under their stated hypotheses, including the rational score bounds and constructions. The separate [Python checks](check.py) enumerate actual subsets over 28,034 ordered histogram pairs, compare 7,969 minimum sizes and test all terminal intervals through 40 candidates. Python itself is outside the formal proof.

## Context and credit

The translation formula is classical binomial inversion. [Chen et al.](https://arxiv.org/abs/2107.03374) give the empirical estimator. [Singh and Singh](https://arxiv.org/abs/2609.09245) study identification under a fixed rollout budget. [Liu](https://arxiv.org/abs/2610.39295) studies distributional mechanisms for pass@k crossings. Here the question is exact feasibility and extremal margins of finite histograms. Priority is unconfirmed. This preprint has not been peer reviewed.

Ziren TANG initiated the project and requested independent derivation, formal verification and public release. OpenAI Codex, an AI system, derived the results, wrote the proofs, code and note, and ran the checks.

## 中文摘要

假设每道题、每个模型都固定生成 $b$ 个候选，各档预算复用同一批结果，题目等权。若两模型从第 $s$ 档到第 $b$ 档每一步都严格交换名次，所需最少题数恰为二项式系数的尾和。覆盖全部预算时，最少需要 $2^b-1$ 道题。即使题数不限，最小绝对分差也至多为 $2/(3^b-1)$，且能达到。通用结论已由 Lean 验证。估计真实模型能力、外推至更大预算、检验四舍五入后的分数均超出这套精确差值检验的适用范围。
