# Binmore, Rubinstein and Wolinsky (1986) · The Nash Bargaining Solution in Economic Modelling

### Linear time preference — Papers.BinmoreRubinsteinWolinsky1986.strategicLimit

- **Book** — [Proposition 4, p. 183](../../papers/README.md).
- **Type** — Theorem, explicit specialization.
- **Statement** — Any first-proposer equilibrium payoff selection converges to the weighted Nash allocation as the spacing between offers decreases to zero.
- **Lean names** — `realizeRates`, `patience`, `nashLimit`, `orderGap`. See [Patience.lean](../../papers/lean/Papers/BinmoreRubinsteinWolinsky1986/Patience.lean).

| Book | Lean hypothesis | Status | Reason |
|---|---|---|---|
| Positive impatience | `hu : 0 < u` | DRIFT | First player's linear share utility and exponential impatience specialize general preferences. |
| Positive impatience | `hv : 0 < v` | DRIFT | Same specialization for the second player. |
| Equilibrium outcome indexed by spacing | `f : ℝ → ℝ` | LEAN-ONLY | Only positive arguments enter the right-hand limit. |
| Perfect equilibrium | `eq` contains `SPE g s` | FAITHFUL | An arbitrary choice for each positive spacing. |
| No exit advantage | `∀ i, g.floor i = 0` | LEAN-ONLY | The extra zero action is strictly worse than waiting at any equilibrium. |
| Factor representation | `g.d true = disc u t`, `g.d false = disc v t` | DRIFT | Explicit exponential discount factors on linear shares. |
| Initial agreement | `f t = s.p true []` | FAITHFUL | Reads the first proposer's value at the empty history. |
| — (conclusion) — | `Tendsto f (𝓝[>] 0) (𝓝 (weight u v))` | DRIFT | Closed-form first component in this special case. The second player's proposing case follows by exchanging rates. |

- **Instances** — No abstract carrier instances.
- **Laundering check** — `realizeRates` constructs the required witnesses. Neither convergence nor the share formula is a premise of `strategicLimit`.
- **Verdict** — The explicit exponential linear-share specialization does not cover general preferences or exogenous breakdown.

### Quantitative extensions

| Declaration | Extra input | Conclusion |
|---|---|---|
| `intervalBound` | Positive spacing, positive rates | Premium between zero and the exponential envelope, bounded in turn by the linear envelope. |
| `orderGap` | Same inputs | The Nash share lies between the two orders. Their gap is at most twice the linear envelope. |
| `sharp` | `0 < ε` and `ε < 1` | At unit spacing a pair of positive rates exceeds the proposed reduced envelope. Rates depend on ε. |
| `jointTest` | Natural pair count and real tolerance | Both parities pass exactly when both directional tests pass. |
| `nashLimit` | Feasible competitor distinct from the limiting weight | Strict weighted product comparison. |
