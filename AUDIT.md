# Audit of the general lie bound · 18 December 2026

**Verdict.** I found no flaw in the argument or mismatch with Problem 1. I found no prior general solution in the sources checked. The proof is a short extension of the one-lie result, so priority and publication significance remain uncertain. This is an independent check of the formulation and proof steps within this project, not external peer review.

## Check against the journal

[Gupta and Katona, Journal of Statistical Theory and Practice 20, 47 (2026)](https://doi.org/10.1007/s42519-026-00560-9) appeared 18 March 2026. [Pages 1–3](https://link.springer.com/content/pdf/10.1007/s42519-026-00560-9.pdf) give the rules and Theorem 2.1. [Page 6](https://link.springer.com/content/pdf/10.1007/s42519-026-00560-9.pdf#page=6) asks for the non-adaptive optimum for up to t lies in Problem 1. The [preprint, p. 7](https://arxiv.org/pdf/2507.13948#page=7) agrees. The adaptive one-lie question is Problem 2.

| Rule | Formal check |
|---|---|
| Unknown excellent set, possibly empty | Every S contained in U, including empty and full sets |
| One yes/no OR test per pool | yes takes precisely the occurrence indices whose pool intersects S |
| Pools chosen in advance and may repeat | One fixed incidence relation. Distinct indices can have identical pools |
| At most t wrong answers in total | Any subset of test indices with size at most t, toggled in either direction |
| Output one excellent item or certify emptiness | One function of the received transcript returns some x or none |
| Minimize number of tests | A design attaining the formula and a lower bound for every finite design |

One interpretive detail matters. Page 3 lists multiplicities 1, 2 or 3 specifically under the one-lie assumption. Problem 1 varies that assumption. We follow the ordinary repeated-test interpretation. Even if the analogous cap of 2t+1 is imposed, the construction respects it. At n=1 all occurrences are the same pool. A permanent cap of three would make the n=1 case impossible for t≥2. The paper does not specify such an additional restriction for Problem 1.

## Fault checks

- **Decoder order.** AuditExcellent.lean independently models an adversary choosing lie positions and proves equivalence to the original compatible-world definition. A single decoder must work for every hidden set and every legal lie mask. Infeasible transcripts impose no requirement. This equivalence reuses the original theorem for the numerical bounds.
- **No hidden assumption that there is a unique excellent item.** In the upper bound the selected bad item and any genuine item give disjoint groups of lying occurrences. A tie would already require at least t+1 lies.
- **No double counting.** The induction measures the number of positive tests at each hidden set. Removing the output item can only remove positive tests. The decreases are disjoint along the chain and concern the same fixed tests.
- **Last item.** To confuse an empty world and a nonempty one, up to t errors are available in each alternative world. This explains 2t+1 in the base case. For later removals a single truthful transcript gives the weaker t+1 increment, which suffices.
- **Independent rerun.** Both modules passed Lean 4.19.0 with Mathlib v4.19.0. Both theorem checks reported only propext, Classical.choice and Quot.sound. No sorry or native_decide. Python output matched the saved counts exactly. The 368,209 rejected multisets are finite checks at one below optimum in seven small parameter settings, not the general proof.

## Priority and proof overlap

[OpenAlex](https://api.openalex.org/works?filter=cites:W7138440740&select=id,title,doi,publication_date) returned the same work ID W7138440740 for the article and preprint, with one citing paper. [K G and Kim, May 2026](https://arxiv.org/pdf/2605.15612) study expected cost in a statistical model with noiseless tests and two rounds. Their future work discusses noise. They do not give this theorem. [Crossref](https://api.crossref.org/works/10.1007/s42519-026-00560-9) reported zero references to the journal DOI. Semantic Scholar returned HTTP 429. Citation services have different coverage.

Searches also used the title, DOI, arXiv ID, authors, excellent element, one defective, partial recovery, unknown defectives, deterministic nonadaptive group testing, adversarial errors, multiple lies and variants. Targeted searches included arXiv, Hexagon, Zenodo, GitHub, OpenReview and MathOverflow. [Bshouty and Haddad-Zaknoon](https://doi.org/10.1007/s10878-026-01394-8) study partial recovery and give a linear-order deterministic non-adaptive result without our bounded adversarial flips. [Ahlswede, Deppe and Lebedev](https://www.moi.math.bas.bg/moiuser/~ACCT2012/b2.pdf) consider different assumptions on defectives and tests. Neither supplies the exact t-lie optimum. These searches cannot rule out unindexed, independent or unpublished work.

**Simple modification test.** The paper's Theorem 2.1 already uses two individual tests per item and one global test. Its Lemma 2.4 and induction already exploit repeated singletons. Generalizing the private test count from 2 to t+1 and the last-item count from 3 to 2t+1 is natural. The maximum-score decoder replaces their one-lie case analysis. Our lower bound avoids the auxiliary characterization by looking directly at a truthful transcript. These are short changes. The defensible claim is a Lean-verified solution to the published Problem 1, with no earlier general solution found. Avoid claiming a new proof technique or first discovery.

## Recheck

In a project with Lean 4.19.0 and Mathlib v4.19.0, from this directory run

```sh
lake env lean -o Excellent.olean Excellent.lean
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean AuditExcellent.lean'
python3 excellent_test.py
```
