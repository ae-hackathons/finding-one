# Indago verification for One Paper, Three Search Problems

## Revision 2

The original report questioned whether the finite procedure solved Problem 3. The revision separates that algorithm from explicit formulas. It gives exact fixed and adaptive minima when the target is at least the number of items, and matching order bounds for truthful adaptive testing. The general explicit minimum remains open here. The new bounds are paper proofs. [Independent checks](count_cases.py) reproduce seven small count games.

[Hunt.firstPositive](Table.lean) now proves the existence and minimality of the first positive table entry within 3n queries. [Many.profileCriterion](Minimum.lean) gives the feasibility equivalence at every depth, the stopping bound and the minimum in one statement. All 127 theorem declarations in 18 modules passed local kernel replay with only standard axioms. See the [fresh Lean build](proof-check.txt).

The revision also defines the state classes, states the volume inequality, clarifies the branch contraction, spells out repetition limits and distinguishes numerical output from the formal recurrence. The submission package separates the Python checks from the Lean build.

The hosted verdict below applies to the original submission.

## Original revision

Checked [revision e47d3319](https://github.com/ae-hackathons/finding-one/tree/e47d3319651fea44c181c04cbf114cb31d4cab5c) with Lean and Mathlib 4.19.0.

## Hosted review of the original submission

Indago marked the paper “blocked”. The reviewers disagreed on whether the recurrence in Theorem 5 fully answers the question about finding several good items.

The hosted review flagged differences between the written and formal statements of Theorems 1 and 5. Three claims were blocked, one was contested, five received no objection and twenty remained unchecked. The hosted Lean build succeeded. A separate computation rerun was inconclusive because the sandbox lacked Lake.

[Read the Indago report](https://indago.ae.studio/submissions/ea46d425-46fe-4716-b9b1-0edf894156f3) (AE Studio sign-in).

## Original local kernel replay

Indago’s local Lean checker passed 125 theorem declarations in 18 modules. No checked module had a kernel rejection. The theorem dependencies used only standard Lean axioms.

The local run used [Indago’s Check.lean](https://github.com/ae-hackathons/indago/blob/5411ece1c63b38e4ed3aba070a323145e93eec06/backend/proofaudit/checks/lean/Check.lean) on macOS. Each source was compiled in dependency order. The checker read the compiled modules as data and replayed the declarations in Lean’s kernel. This checks the formal statements as written. Establishing whether they capture the claims in the paper requires a separate review.

| Module | Theorem declarations |
|---|---:|
| [Excellent.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/Excellent.lean) | 9 |
| [AuditExcellent.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/AuditExcellent.lean) | 5 |
| [Game.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/Game.lean) | 13 |
| [Numbers.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/Numbers.lean) | 3 |
| [Merge.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/Merge.lean) | 15 |
| [Lower.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/Lower.lean) | 12 |
| [Build.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/Build.lean) | 14 |
| [Complete.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/Complete.lean) | 4 |
| [Fixed.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/Fixed.lean) | 2 |
| [Profiles.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/Profiles.lean) | 7 |
| [Front.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/Front.lean) | 7 |
| [Support.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/Support.lean) | 8 |
| [General.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/General.lean) | 3 |
| [Minimum.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/Minimum.lean) | 4 |
| [RunProfiles.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/RunProfiles.lean) | 0 |
| [Table.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/Table.lean) | 7 |
| [RunTable.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/RunTable.lean) | 0 |
| [Two.lean](https://github.com/ae-hackathons/finding-one/blob/e47d3319651fea44c181c04cbf114cb31d4cab5c/Two.lean) | 12 |
| **Total** | **125** |

A module with zero theorem declarations can still supply definitions or run computations.
