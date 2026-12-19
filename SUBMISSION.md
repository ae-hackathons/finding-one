# One Paper, Three Search Problems

## Description

Fourteen items take seven questions. Fifteen take eight. Why does a single extra item break the plan?

Ask whether any item in a group is good. You can change your next question after each answer, but one answer may be a lie. We proved how to calculate the fewest questions that always find a good item or certify that none exists, for every group size. Try the game and see why two good items can make the search harder.

The project addresses three questions posed by Gupta and Katona. For tests fixed in advance we give an exact formula for any lie limit. For finding several good items we give an exact recurrence, which can grow expensive. Lean 4 verifies the proofs.

## Submission fields

- Team lead — Tiago de Gaspari
- Category — Other
- Tags — Group testing, algorithms, combinatorics, Lean 4
- [Interactive demo](https://ae-hackathons.github.io/finding-one/)
- [GitHub project](https://github.com/ae-hackathons/finding-one)
- [Presentation](https://ae-hackathons.github.io/finding-one/talk.pdf) and [five-minute script](TALK.md)
- [Cover image](https://ae-hackathons.github.io/finding-one/cover.png)
- [Full proof](https://ae-hackathons.github.io/finding-one/paper.pdf) and [main Lean theorem](https://github.com/ae-hackathons/finding-one/blob/main/Table.lean)
- [Original problems](https://arxiv.org/pdf/2507.13948#page=7)

The third question allows a count alone when fewer than the target number are good. The Eighth Question and Finding Two are companion demonstrations. OpenAI Codex assisted with the research, proofs, code and presentation. Publication priority remains unconfirmed.
