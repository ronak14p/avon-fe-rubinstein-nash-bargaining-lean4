# Bargaining under two clocks

[Read the 13-page paper](main.pdf) · [Lean entry point](papers/lean/Papers.lean) · [Sources](papers/README.md) · [Assumption records](ledger/paper-reference/) · [Theorem signatures](assumptions.tsv)

This standalone package proves the two-person Nash characterization on compact convex gain sets, the interior-discount alternating-offers equilibrium and its linear time-preference limit. The equilibrium proof uses arbitrary finite histories, certifies unilateral deviations at both kinds of decision node and proves uniqueness of all baseline pure actions.

## Main results

- The Nash rule is equivalent to maximizing the product of individually rational gains. A separate weighted product on the unit simplex has unique optimum at its first weight.
- With factors a and b strictly between zero and one the first proposer keeps (1−b)/(1−ab). An exit payoff available to player two as responder changes that division exactly when it exceeds the baseline responder payment.
- With zero terminal payoffs, the difference between the shares at 2n+1 and 2n offers equals (ab)ⁿ. A separate clipped recursion gives the first binding deadline for a responder option.
- At positive rates u and v the equilibrium converges to v/(u+v). The premium is at most uvΔ/(u+v), with optimal uniform multiplier one. The joint test decides whether both adjacent deadline parities lie within tolerance.

## Rebuild

Use Lean and Mathlib 4.33.1, Python 3.10 or later, Bash, GNU core utilities, Tectonic 0.17.0, Poppler and qpdf. With the pinned Lean tools on PATH, provision the Mathlib cache with `lake exe cache get` on a fresh installation. If the Tectonic bundle is empty, run `tectonic -Z deterministic-mode main.tex` once with network access to populate it. Then run the following from this directory.

```sh
bash build.sh
```

The build uses cached TeX resources and a fixed source epoch. Exact PDF bytes depend on the same engine, fonts and bundle. The library needs no published paper PDFs. The dependency cache is excluded from the manifest. The checksum list covers every other regular file except itself.

For just the independent checks run `python3 verify.py`. This standard-library program regenerates two vector figures and the example table. It uses exact rational arithmetic including alternating-series bounds for exponential inputs. See [verification output](verification.txt).

After `lake build`, run `python3 audit.py` to regenerate [Audit.lean](Audit.lean), the signature inventory and [axiom receipts](axioms.txt). All 61 named theorems are checked. There are no custom axioms or proof placeholders.

## Scope and integration

The [source records](papers/README.md) distinguish classical claims from the quantitative extensions. No claim of literature-wide priority is made.

The layout follows the [Papers library](https://github.com/formal-economics/formal-economics/tree/main/papers/lean/Papers). The root import file contains only this package's imports. During integration append these imports to the host list and preserve its existing entries. The [host toolchain](https://github.com/formal-economics/formal-economics/blob/main/lean-toolchain) inspected during preparation was 4.31.0. Compilation and the assumption records here have not been audited in that environment.
