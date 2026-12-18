# Finding One Good Item When Answers Can Lie

How many yes/no tests do you need to find one good item, or certify that none exist, if up to t answers can be wrong?

We used AI and Lean 4 to solve Problem 1 posed by Gupta and Katona in 2026. For n items, the exact minimum is n(t + 1) + t tests when all questions are fixed in advance. We verified both the strategy and the proof that fewer tests cannot guarantee success.

The problem grew out of our work on AI oversight. It gives a precise guarantee when reports can be wrong and the total number of errors is bounded. Open the demo, choose the good items, and try to fool the decoder by flipping answers.

## Try it

Open fixed.html locally. With the default two lies, turn B and D off and flip two answers to Yes. The decoder still correctly reports an empty group. Reset, then flip two of B's answers to No. D wins.

[Original problem, page 7](https://arxiv.org/pdf/2507.13948#page=7) · [Proof](EXCELLENT.md) · [Audit and scope](AUDIT.md)

## Verify

With Lean 4.19.0, Lake and Python 3.11 installed, run

```sh
lake update
lake exe cache get
lake build
python3 excellent_test.py
```

The Lean modules were checked in the original Mathlib environment. The standalone Lake setup has not been built from scratch. The audit connects the original theorem to an explicit decoder and adversarial error mask. No claim of publication priority or real-world agent reliability is implied.
