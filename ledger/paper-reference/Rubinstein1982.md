# Rubinstein (1982) · Perfect Equilibrium in a Bargaining Model

### Interior fixed discounts — Papers.Rubinstein1982.uniqueSPE

- **Book** — [Rubinstein, Conclusion 2, p. 108](../../papers/README.md).
- **Type** — Theorem, strict-discount specialization and full-profile extension.
- **Statement** — The first player receives the stated equilibrium partition immediately. Both offers and responses are unique for the interior game.
- **Lean names** — `noExit`, `immediate`, `allReplies`, `existsSPE`, `noDeviation`, `noResponseDeviation`. See [Offers.lean](../../papers/lean/Papers/Rubinstein1982/Offers.lean).

| Book | Lean hypothesis | Status | Reason |
|---|---|---|---|
| Two alternating players | `i : Bool`, `!i` | LEAN-ONLY | True labels the first player. Negation exchanges roles. |
| Division of a unit | `Share` | FAITHFUL | Offer names the responder's share in the closed unit interval. |
| Observable rejected offers | `Hist` | FAITHFUL | Reverse chronological order preserves every finite history. |
| Fixed discount factors | `Game.d` | FAITHFUL | One factor per player and per period. |
| Interior case | `Game.pos`, `Game.lt` | DRIFT | Deliberate restriction versus Conclusion 2. Neither endpoint is treated. Strict delay loss and positive continuation force unique actions. |
| No positive quit payoff | `zero : ∀ i, g.floor i = 0` | DRIFT | Extra zero quit action. Positive continuation in the constructed solution and the extrema argument rule it out at every offer. |
| — (conclusion) — | `∃! s, SPE g s` | DRIFT | Strengthens partition uniqueness to pure profile uniqueness for this specialization. |

- **Instances** — No abstract carrier instances.
- **Laundering check** — The existence proof constructs a profile. The uniqueness proof places no stationarity requirement on rivals.
- **Verdict** — Interior discounts, a zero quit action and full-profile uniqueness are deliberate differences from the printed partition result.

### Equilibrium fields and outside options

| Field | Meaning | Use |
|---|---|---|
| `SPE.pn`, `SPE.rn` | Nonnegative continuation values | Bounds zero payoffs including infinite delay. |
| `SPE.resource` | Total value at most one | Extrema and strict loss from delay. |
| `SPE.pc`, `SPE.rc` | Values follow prescribed actions | Excludes fictitious immediate payments. |
| `SPE.bestP` | Every possible offer tested | Includes strict improvements over the upper continuation bound. |
| `SPE.bestR` | All three replies tested after every offer | Also covers deviations starting at off-path response nodes. |
| `Game.nonneg`, `Game.small` | Each exit floor lies in the half-open unit interval | The quitting player receives the floor, the other receives zero. |
| `g.floor true = 0` | Only the second player can have a positive floor | Used by `rubinstein`, `existsSPE` and `outsideOption`. |
| Conclusion | `outsideOption` | Maximum of the baseline responder payment and the exit floor. Off-path ties may remain. |

The exit protocol is a separate specialization motivated by Binmore, Rubinstein and Wolinsky (1986), Proposition 6. It does not assert their complete general-preference statement.

### Finite extension — Papers.Rubinstein1982.deadlineValue

See [Horizon.lean](../../papers/lean/Papers/Rubinstein1982/Horizon.lean). The finite results are independent targets.

| Field or binder | Meaning | Use |
|---|---|---|
| `Deadline.endP`, `Deadline.endR` | No payment on expiration | Terminal condition. |
| `Deadline.pn` | Nonnegative proposer value | Makes the strict intermediate deviation feasible. |
| `Deadline.outcome` | Responder can continue. Total equals one or is bounded by the larger discount. | Permits delay until excluded by the proof. |
| `Deadline.dev` | A strictly acceptable share is available | Does not force a reply at equality. |
| `Deadline` | Only discount fields of the game are used | Baseline deadline payoffs exclude exit. |
| `d : 0 < 1-a*b` | Nonzero denominator | Suffices for parity identities. Convergence also uses interior factors. |
| `cn : 0 ≤ c`, `cl : c < 1` | Player two can exit as responder | `exitParity` connects one-offer and two-offer recursions. |
| `q : 0 ≤ a*b`, `start : seed ≤ C` | Nondecreasing clipped map with admissible seed | `cappedFormula` includes both parities. |
| Conclusion | `firstBinding` | Necessary and sufficient equality test for a given even deadline. |
