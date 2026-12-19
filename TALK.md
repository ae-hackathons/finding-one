# One Paper, Three Search Problems

## Five-minute version

Open the [slides](talk.pdf) and [demo](https://ae-hackathons.github.io/finding-one/). The full deck includes worked examples for questions from the audience. Use pages 1–3, 13–16 and 21 for a short talk.

### Pages 1–3 · The game · 45 seconds

Imagine a box of light bulbs. We can test a whole handful at once. The tester says yes if at least one lights up. We need to hand someone a working bulb or tell them the box is empty of working bulbs. We know the tester can give one wrong answer. For our main result we get to choose each new handful after seeing earlier answers.

Gupta and Katona asked three versions of this question. Today I’ll focus on the one where we can change our minds after each test. Skip to page 13.

### Page 13 · Why fifteen is hard · 55 seconds

Move the slider from 14 to 15. Why would one more bulb cost a whole extra test? Suppose we had only seven tests. We could hear 128 different strings of yes and no. There are 16 simple situations to worry about, one for each possible lone working bulb, plus none working. Each needs eight different strings, since the tester might lie on any of seven tests or tell the truth throughout. All 128 strings are taken.

### Pages 14–15 · A pair breaks the plan · 80 seconds

To fit everything, both answers to the first test need exactly half the strings. That forces us to test eight bulbs. Suppose we hear yes. The second test has to leave out one of those eight and include one new bulb. Otherwise one side of the split is too crowded. Call the omitted bulb A and the new bulb B.

Suppose we hear yes again. If only A works, the second answer was a lie. If only B works, the first answer was a lie. We have one remaining string for each of those situations. But what if both work? Both answers could be true. We still have five tests left, so the pair needs six possible endings. We only have two endings that can return A or B. That rules out seven tests. The game demonstrates a strategy using eight.

### Page 16 · How we handle any size · 70 seconds

There are far too many possible groups of working bulbs to draw every decision tree. Instead we keep counts. Which bulbs could work alone with a lie still available? Which have already used it? Which could be present alongside another bulb?

The proof shows how to treat two bulbs as one in part of the argument. Imagine they always occur together. Testing either now tests the pair, and naming either succeeds. A guaranteed strategy must handle this possibility. Pairing in this way rules out extra kinds of tests we might otherwise need to examine. We then work backward and show how to turn each feasible choice into actual tests.

### Page 21 · Why this matters · 50 seconds

For any number of bulbs we can now calculate the fewest questions needed, including a proof that one fewer cannot guarantee success. With a fixed test plan we also know the exact cost for any limit on lies. To find several bulbs we have a general calculation, though it gets expensive quickly. Lean checked these mathematical guarantees. Applying them in practice would require a tester with exactly these rules.

## Questions from the audience

- For the 14-test example with four bulbs and two lies, use pages 4–12.
- For finding two bulbs, use pages 17–20.
- For the equations and the reason both branches work, see the [paper](paper.pdf), Sections 2 and 3.

## Formal proof in Lean 4

[Slides 22–27](talk.pdf#page=22) explain the proof and show the Lean code for the main steps. The appendix speaker notes contain the full source. The [Lean project](lean-proof.zip) includes the source files, build instructions and verification log. The same ZIP is attached to the PDF.

### 22. Fixed tests with up to t lies

Ask about each item t + 1 times and the whole set t times. More than t yes answers certify that some item is good. A bad item needs at least t + 1 lies to tie a good item on individual votes.

The next slide continues the proof. U is the universe, R indexes tests and solves requires a common correct output for every possible transcript.

### 23. Why fewer fixed tests fail

Remove the item named on truthful replies. If at most t answers change, lies can reproduce the old replies and force an error. Repeat to the last item. Distinguishing it from none takes 2t + 1 answers.

The n minus one deletions consume disjoint sets of positive answers. Adding the last 2t + 1 gives the construction’s size.

### 24. Which adaptive strategies can win?

With one lie, a singleton with its lie available needs d + 1 endings. A singleton that used it needs one. The proof also tracks which items can occur together, because counting endings alone can miss an obstruction.

For necessity, restrict the yes branch by pairing omitted fresh items with tested optional ones. For sufficiency, divide the spent items between the two branches using the available capacities.

### 25. The table gives the exact minimum

At the start all n items and the empty case still have one lie available. The table records whether the two possible replies both leave enough questions. The equivalence below proves both directions for every n and d.

The arguments 2 and n encode the fresh empty case and all n fresh items. The formal table computes each depth from the preceding one.

### 26. Finding several good items

For each answer history, keep the sets with at most t disagreements. A valid output names s items common to all those sets, or gives their common size if it is below s. Fixed tests share their next question across histories.

The proof uses profiles of the items sharing a test history. The first part of exactMinimum establishes feasibility. The next slide gives minimality.

### 27. Why the search can stop

Repeating each singleton test 2t + 1 times recovers every label by majority. This gives a finite upper bound. Within it the algorithm checks every depth using the exact profile recurrence. Larger depths cannot improve the minimum.

The code completes exactMinimum. This general recurrence can be expensive. The one-lie table on the previous slides is a separate, smaller computation.
