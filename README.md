# Formalization of the maximal number of relevant variables of a Boolean function

This project uses Lean to verify **Theorem 1** from the following paper:

> Franck Barthe, Paata Ivanisvili, Andreas Malliaris and Xinyuan Xie, *The maximal number of relevant variables of a Boolean function*.
>
> Paper PDF: [paper/maximal-relevant-variables.pdf](paper/maximal-relevant-variables.pdf)

## Mathematical statements

For a real-valued function $f$ on the cube $\{-1,1\}^n$, a variable $x_i$ is **relevant** if changing the sign of the $i$-th coordinate changes the value of $f$ at some point of the cube. Let $\mathrm{R}(f)$ be the set of indices of the relevant variables of $f$ and $R(f) = |\mathrm{R}(f)|$.

Every $f : \{-1,1\}^n \to \mathbb{R}$ has a unique **Walsh expansion**

$$ f = \sum_{T \subseteq [n]} \hat{f}(T)\, w_T, \qquad w_T(x) = \prod_{j \in T} x_j, \qquad \hat{f}(T) = \mathbb{E}\,[f\, w_T], $$

where the expectation is for the uniform measure on $\{-1,1\}^n$. The **degree** of $f$ is $\deg(f) = \max\{\, |T| : \hat{f}(T) \neq 0 \,\}$.

A function $f : \{-1,1\}^n \to \{-1,1\}$ is called **Boolean**. With

$$ R_d = \max\{\, R(f) : f : \{-1,1\}^n \to \{-1,1\},\ \deg(f) \le d,\ n \ge 1 \,\}, $$

the paper proves the following.

<a name="theorem-1"></a>

**Theorem 1.** For every $d \ge 2$, $R_d = 2 R_{d-1} + 2$. Thus $R_d = 3 \cdot 2^{d-1} - 2$ for $d \ge 1$.

## Why the Lean statement matches the paper

The Challenge file [Challenge.lean](Challenge.lean) states Theorem 1 with definitions that transcribe the paper line by line. In plain mathematics:

* **The cube and Boolean functions.** The paper works on $\{-1,1\}^n$, valued in $\{-1,1\}$. The set of signs $\{-1,1\}$ is exactly the group of units $\mathbb{Z}^\times$ of the integers, so `Cube n` is `Fin n → ℤˣ` and `BooleanFunction n` is `Cube n → ℤˣ`. No separate constraint "the value is $\pm 1$" is needed, because `ℤˣ` *is* the two-element set of signs.

* **The Walsh functions and coefficients.** `walsh T x` is $w_T(x) = \prod_{j \in T} x_j$, and `walshCoeff f T` is $\hat{f}(T) = 2^{-n} \sum_x f(x)\, w_T(x)$, which is precisely $\mathbb{E}\,[f\, w_T]$ for the uniform measure. The expansion $f = \sum_T \hat{f}(T) w_T$ and the uniqueness of the coefficients are proved as `walsh_expansion` and `walshCoeff_unique`, so this `walshCoeff` is the Walsh expansion of the paper.

* **The degree.** `degree f` is the supremum of $|T|$ over the spectrum support $S(f) = \{T : \hat{f}(T) \neq 0\}$, i.e. $\max\{|T| : \hat{f}(T) \neq 0\}$, matching $\deg(f)$. (The supremum of a finite set of natural numbers is its maximum, and the empty supremum is $0$.)

* **Relevant variables.** `IsRelevant f i` says that for some point $x$ of the cube, flipping the $i$-th sign changes the value of $f$: $f(x^{\oplus i}) \neq f(x)$. This is exactly the paper's notion that $x_i$ is a relevant variable, so `relevantSet f` is $\mathrm{R}(f)$ and its cardinality is $R(f)$.

* **The maximum over all $n$.** `relevantCounts d` is the set of all values $R(f)$ attained by some Boolean $f$ on some cube with $\deg(f) \le d$ and $n \ge 1$, and `maxRelevant d` is its supremum, matching $R_d = \max\{R(f) : \dots\}$. The supremum is attained (`maxRelevant_isGreatest`), so it is a genuine maximum; this is why the Lean statement may write `sSup` without weakening the claim.

* **The theorem.** `theorem_1` is the conjunction of the two assertions of Theorem 1: $R_d = 2 R_{d-1} + 2$ for every $d \ge 2$, and $R_d = 3 \cdot 2^{d-1} - 2$ for every $d \ge 1$ (the subtraction is in $\mathbb{N}$, and $3 \cdot 2^{d-1} \ge 2$, so it is the ordinary value).

## Verification

To verify the correctness of Theorem 1 in Lean, one only needs to check that the statements and definitions in [Challenge.lean](Challenge.lean) match the statement above, and confirm that `lake comparator` succeeds.

Run it locally with:

```bash
lake exe cache get   # fetch the Mathlib build cache
lake build           # build the Challenge and the Solution
bash scripts/verify-comparator.sh
```

Note: Here, we use the ["gold standard"](https://lean-lang.org/doc/reference/latest/ValidatingProofs/#validating-comparator) for validating proofs in Lean, and we refer readers to ["Challenges and External Checkers"](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator) for details on how it works.

The configuration [comparator.json](comparator.json) lists `MaximalRelevantVariables.walshCoeff` under `definition_names`. The literal `2` in `walshCoeff` makes Lean lift an auxiliary `OfNat` proof to a module-private constant whose name embeds the module it is elaborated in, so the `walshCoeff` of the self-contained `Challenge` and the identical one rebuilt for the `Solution` can never be compared *structurally*, even though they are the same definition character for character. A definition hole makes the comparator check that the two agree on **type**, while every other definition is still checked by **value**. This does not weaken the result: `walsh_expansion` together with `walshCoeff_unique` force `walshCoeff` to be the unique coefficient function of the Walsh expansion (relative to `walsh`, which is checked by value), so no other `walshCoeff` could satisfy both theorems.
