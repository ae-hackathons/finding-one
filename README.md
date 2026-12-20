# One Paper, Three Search Problems

> **Indago · Hosted review**
>
> Indago blocked the original paper over the scope of Problem 3. The revision gives new bounds and passed 127 local Lean theorem checks. The new bounds are proved on paper.
>
> [Indago report](https://indago.ae.studio/submissions/ea46d425-46fe-4716-b9b1-0edf894156f3) (AE Studio sign-in) · [Revision and verification record](INDAGO.md)

**Formal proof in Lean 4**

[Slides 22–27](talk.pdf#page=22) explain the proof and show the Lean code for the main steps. The speaker notes document the original proof. The [Lean project](lean-proof.zip) includes the source files, build instructions and verification log. Use the linked ZIP for the revised sources.

[Full paper](https://ae-hackathons.github.io/finding-one/paper.pdf) · [LaTeX source](paper.tex) · [Public slides](https://ae-hackathons.github.io/finding-one/talk.pdf) · [Five-minute talk](TALK.md) · [Submission](SUBMISSION.md) · [Fresh Lean build](proof-check.txt)

[Interactive experiments](https://ae-hackathons.github.io/finding-one/) · [Google Slides](https://docs.google.com/presentation/d/1Jq3xBg01hgaE_Javw3WVW6I0HSFz_m0Gmy10iTPpNMA/edit) · [Lean and experiment logs](verification.txt)

[Gupta and Katona, page 6](https://link.springer.com/content/pdf/10.1007/s42519-026-00560-9.pdf#page=6) ask three questions. A test reports whether a chosen group contains at least one good item. Any subset can be good, including none. We minimize the worst-case number of tests. Repetitions are allowed and a lie flips one answer. Adaptive tests can depend on earlier replies.

**Main result.** With one false answer and adaptive tests, seven questions suffice for 14 items, but 15 items need eight. [The exact table](Table.lean) works for every input size. The [paper](paper.pdf) proves why the table captures every strategy.

## 1. Find one with fixed tests

For n ≥ 1 and at most t lies the minimum is n(t+1)+t. Ask about each item t+1 times and the full group t times. At most t yes answers means empty. Otherwise pick a highest-scoring item. To make a bad item tie a good one requires at least t+1 lies. For the lower bound, deleting the output on a truthful transcript must change at least t+1 answers. Continue until one item remains, where distinguishing it from empty needs 2t+1 tests.

[Proof](Excellent.lean) · [Decoder audit](AuditExcellent.lean) · [Details](PROBLEM1.md)

## 2. Find one with a single lie and adaptive tests

The answer for every n is the first depth d with a positive entry in row z=2, column a=n of [Hunt.calculator](Table.lean). Each row uses only the previous depth. Computing through depth d takes O(d n²) arithmetic operations with a rolling table. Empty input needs no tests. Repeating every individual test three times always provides a finite stopping point.

| Questions | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|
| Maximum items | 3 | 7 | 14 | 26 | 48 | 89 | 167 | 311 |

### How the table works

An item is fresh if its singleton case still has a lie. Optional items have spent their singleton lie but can accompany fresh items in truthful worlds. Other spent items cannot occur in fresh worlds. The empty case has status z equal to 0 (excluded), 1 (spent) or 2 (fresh). Its weight at depth d is respectively 0, 1 or d+1. Each fresh singleton needs d+1 distinct endings and each spent one needs one. Their outputs are disjoint.

The entry is zero for an impossible state, otherwise one plus the maximum number of optional items when there are a fresh items and no other spent items. Additional spent items use spare volume. At depth zero only one output fits. At each larger depth try every number i of fresh items to ask about. With x = a−i, the yes branch must accommodate i fresh items and x optional ones. The no branch keeps x fresh items and must reserve i spent slots. Only when x = 0 can we also ask about optional items, up to the yes branch’s spare optional capacity. Add the two optional allowances in that case. Take the best split and cap it by the total available volume. [Numbers](Numbers.lean) and [Table](Table.lean) give the exact arithmetic.

Why can we restrict the questions? If a test omits x fresh items and includes k optional ones, pair up min(x,k) of them across the boundary. On yes, restrict each pair to occur together. Each pair acts as one fresh item because either member is an acceptable output. On no, demote the same number of fresh items to optional. These two restrictions force the numerical inequalities for a split with more fresh items asked and fewer optional ones. This argument restricts different branches separately. It does not assume a particular hidden set before both replies. In the reverse direction, distribute the other spent items between the branches to use their spare volume.

[Model and volume](Game.lean) · [Pair contraction](Merge.lean) · [Necessity](Lower.lean) · [Strategy](Build.lean) · [Equivalence](Complete.lean) · [Python reconstruction](adaptive.py)

## 3. Find s items or report a smaller count

We interpret the fallback literally. The solver need only report the count r when r < s. For positive n and s, [Many.exactMinimum](Minimum.lean) gives a finite algorithm for the minimum for both fixed and adaptive tests and any lie budget t. With no items, zero tests suffice. With truthful fixed tests the answer is n for every positive s by [deletion](Fixed.lean). With truthful adaptive tests and s=2, [Two.exactFamily](Two.lean) gives exactly 2k for 2^k−1 items, k ≥ 3.

For s ≥ n the problem reduces to finding the count. The paper proves exact depths n(t+1)+t adaptively and n(2t+1) with fixed tests. [Small-game checks](count_cases.py) include the two-item, one-lie case with five adaptive and six fixed tests. For truthful adaptive tests and 1 ≤ s ≤ n, the minimum has order s(1 + log₂(n/s)). These new bounds are proved on paper. General explicit minima for the remaining cases are open here.

### A capacity formula for truthful adaptive tests

Classify each remaining item by which earlier positive tests contained it. A profile lists the maximum number of items of each type. With no tests left, a positive test with no remaining items makes the history impossible. Otherwise an item is forced exactly when it is the only remaining member of some positive test. We can stop if at least s are forced or all remaining items are forced. The latter condition matters because deleting any unforced item changes the count without changing a previous answer.

At depth d use a cap of 2^d throughout the calculation. Terminal profiles need only zero, one or the cap in each coordinate. Work backwards. For each type, combine a no profile b and a yes profile c by adding the tested allowance c(in) to min(b, c(out)), capped at the limit. A no removes the tested items. A yes splits the type into two. Every smaller profile also works. At the root there is one type. The largest allowance is the maximum input size. [Profiles](Profiles.lean) and [Profiles.exact](Front.lean) prove both directions. [Python](profiles.py) prunes dominated vectors.

### Allowing lies

Keep all types and track disagreements for each possible answer history. A possible support lists the types present in the hidden set. To certify a name, its type must occur in every possible support and have just one candidate. To certify a count below s, all possible supports must have that size and contain only singleton types. Otherwise two different counts are possible. This explains the three terminal multiplicities. For each tested and untested type take the smaller allowance across both replies, then add them. Fixed tests keep the histories together so that the next question must be shared. Adaptive tests allow separate continuations. Search through n(2t+1) questions, sufficient by majority on each item.

[Terminal proof](Support.lean) · [Both recurrences](General.lean) · [Minimum and finite bound](Minimum.lean)

These are exact recurrences. The general tables can become impractically large even for small depths. We claim neither a simple closed form for every version nor verified publication priority. The group-test model does not establish performance on real AI oversight tasks.

## Reproduce

Use Lean and mathlib 4.19.0, Python 3.11 and Node.js. The log records a local Lean build with cached mathlib. Warnings about unused variables do not introduce axioms.

```sh
sh verify.sh
python3 excellent_test.py
python3 adaptive.py
python3 profiles.py
node eighth-question/test.js
node finding-two/test.js
```

The formal proofs certify mathematical models. The web demos illustrate specific strategies. The one-lie slider uses the table, while the 15-item game uses a separate ordered search. The Python one-lie tests visit every hidden set and every lie position through 16 items. The general Lean smoke test runs through depth two. The default truthful Python examples run through depth four. Run pdflatex paper.tex twice to rebuild the paper.

Tiago de Gaspari. OpenAI Codex assisted with proof development, implementation, verification and presentation.
