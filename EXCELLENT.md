# Finding one excellent item with at most t lies

**Solution to Problem 1 of Gupta and Katona.** See [the journal paper, Theorem 2.1 and Problem 1](https://link.springer.com/content/pdf/10.1007/s42519-026-00560-9.pdf#page=6) and [the authors' preprint, p. 7](https://arxiv.org/pdf/2507.13948#page=7). The adaptive question is their separate Problem 2.

## Theorem

Let U have n ≥ 1 items. The excellent set S can be any subset of U, including the empty set. Each test asks whether a chosen pool meets S. All tests are fixed in advance. Repetitions are allowed, and at most t individual answers may be flipped in either direction. For every received transcript the searcher must produce one guaranteed excellent item or correctly declare that S is empty.

For every integer t ≥ 0 the exact minimum number of tests is

**n(t + 1) + t.**

### Upper bound

Ask about each item alone t + 1 times. Ask about all of U another t times.

If at most t answers in total are yes, declare S empty. Otherwise output any item with the largest number of singleton yes answers.

Indeed, empty S yields at most t yes answers. For nonempty S, some excellent item's t + 1 singleton tests and the t whole-set tests are all truthfully yes. At least t + 1 yes answers survive.

Suppose the selected item x is not excellent. Fix any excellent z. Let c(x) and c(z) count their singleton yes answers. At least c(x) lies occurred on x and t + 1 − c(z) on z. The two groups are disjoint. Since c(x) ≥ c(z), this costs at least t + 1 lies, a contradiction. Ties are safe.

### Lower bound

Fix any successful test family. Write Y(S) for the set of test indices that answer yes truthfully on S. This counts repeated tests separately. We prove for every nonempty S that

|Y(S)| ≥ |S|(t + 1) + t.

First, every nonempty S needs at least 2t + 1 truthful yes answers. Otherwise report yes on any min(t, |Y(S)|) of them and no elsewhere. The result is within t lies of both S and the empty set. No output works for both. This proves the singleton base case.

For |S| ≥ 2, consider the **truthful** transcript Y(S). A successful decoder must select some x in S. If deleting x changed at most t answers, that same transcript could arise from S without x using at most t lies. Then x would be wrong. So deletion changes at least t + 1 answers. Since deleting an excellent item can only turn yes into no, we get

|Y(S)| ≥ |Y(S without x)| + t + 1.

Induction proves the inequality. Taking S = U gives the required lower bound on the total test count. This is where fixing all tests in advance matters. Adaptive tests on different transcripts need not correspond to the same pools.

### Checks and attribution

For t = 0 this yields n. For t = 1 it recovers the paper's 2n + 1, and for n = 1 it yields majority voting with 2t + 1 tests. In the last case singleton and whole-set tests have identical pools but different occurrence indices.

The design scales the authors' original construction. The maximum-score decoder handles any number of incorrect answers. The lower bound is a compact generalization of their deletion approach, expressed directly in terms of truthful transcripts. This is a solution to an explicit problem. The short extension makes independent prior discovery plausible. A targeted search on 18 December 2026 by title, authors, problem wording, nonadaptive group testing with errors and arbitrary numbers of defectives did not locate a prior general solution. Priority is unconfirmed.

### Verification

Excellent.lean formalizes the full finite game and theorem. A finite index set Q records occurrences. The relation pool i x specifies membership of x in test i. For every reported yes set Y contained in Q, solves requires either that all compatible worlds are empty or that one item belongs to every compatible world. These quantifiers ensure the choice can depend on Y alone. Infeasible transcripts impose no constraint. The statement counts tests and makes no runtime claim.

- many proves separation from the empty world.
- bound and lower prove the universal lower bound.
- size and upper prove the test count and correctness of the construction.
- Excellent.problem_one combines both for arbitrary finite nonempty U and every natural t.

Use Lean 4.19.0 and Mathlib v4.19.0. In a Mathlib project run `lake env lean Excellent.lean`. From the original project root with dependencies available run `lake env lean open-search/Excellent.lean`. The proof uses ordinary kernel checking without native_decide. The reported axioms are propext, Classical.choice and Quot.sound. Python supplies separate regression checks, never premises of the theorem.

Run `python3 excellent_test.py` with assertions enabled. Each line beginning “below optimum” lists n, t, test count and number of rejected multisets. The brute-force search permits repeated pools and checks all permissible outputs, without assuming the proposed decoder. It omits empty pools because they supply no information and can always be replaced by a test whose answer is ignored.
