# A feedback code for the 13-cycle: Θ(C₁₃) > 6.3029778883

VOID · 31 December 2026

$$\Theta(C_{13}) > 6.30297788834428154117$$

| Bound | Source |
|---|---|
| 6.302455083464 | Buys, Polak and Zuiddam ([arXiv:2607.29681](https://arxiv.org/abs/2607.29681)) |
| 6.302927071589 | [Long](https://github.com/griffinwork40/shannon-capacity-c15-c19) |
| 6.302930359067 | [Inan](https://github.com/emirhaninan/shannon-capacity-c7) |
| 6.302931380183 | [Sparks](https://github.com/zpsparks2026/falsifai-c13-shannon-capacity) |
| 6.302945035465 | [Ahmed](https://github.com/mustafa-sec/shannon-capacity-c11-c13), 4 December 2026 |
| **6.302977888344** | this repository |

We found no larger bound in papers or on GitHub as of 31 December 2026. If you know of one, please open an issue.

## The code

The blocks are those of Buys, Polak and Zuiddam: the $13^4$ classes of $C_{13}^{\boxtimes 6}$ modulo a lattice. A block $(s_0,s_1,s_2,s_3)$ stands for the 169 words $(a,\ s_0+2a,\ c,\ s_1+11c,\ s_2,\ s_3+a)$ modulo 13, which are pairwise not confusable.

The code is 56 tables. A table without children lists blocks, sorted into cells. A table with children lists rows, and a row takes one cell from each child. The last table's cell 0 is the code. Every two of its words have a place where both hold a block and the two blocks are not confusable.

It starts from Ahmed's certificate and differs from it in three ways, the same as in our [code for the 11-cycle](https://github.com/voidsolana/c11-shannon-capacity).

1. **Feedback.** Tables are used as children of tables they were themselves built from, over and over. Partial codes for the 7-cycle by Abdul-Hadi, Kamieth, Champagne, Pulikkoonattu and Shivaram do this in rounds. Almost all of the gain comes from this step.
2. **Free places.** A row may leave a child's place empty. Such a word separates only on the places it fills, and the empty places are used again by other words.
3. **Tables of the 11-cycle.** The rows of a table name cells, not blocks, so tables made for the 11-cycle can be used here. Several come from Sparks' certificate. Mirror images of tables are used too.

The rows, the children and the blocks were then searched together on one PC.

## Why it proves the bound

1. Give a word $T^{-d}$ if it fixes $d$ blocks. At $T = 371.012034\ldots$ the words of the code weigh more than 1 in total.
2. Fill the empty places and everything after them with shorter sets of the same kind. By induction there are sets of $k$-block words, pairwise not confusable, with at least $T^k/c$ words for every $k$.
3. Each block stands for 169 words, so $\Theta(C_{13})^6 \ge 169\,T$.

## Check it

```sh
bash replay.sh
```

It downloads the two certificates at pinned commits, checks their SHA-256, applies `changes.json`, runs `check.py` with four controls that must fail, writes the tables as Lean files and builds the proof. `bash replay.sh nolean` stops before the Lean build. Sparks' certificate is not copied here because its repository gives no open license for it.

| File | Contents |
|---|---|
| `changes.json`, `build.py` | our tables as changes to the certificates, and the script that puts them together |
| `check.py` | exact check in Python integers |
| `C13/Core.lean` | one table step with free places, proved for any tables |
| `C13/Capacity.lean` | the capacity of the 13-cycle, steps 2 and 3, and the bound |
| `gen.py` | writes `Tables.lean`, `Check0.lean` to `Check9.lean` and `Final.lean` |
| `logs/` | output of both checks |

`C13.c13_bound : (630297788834428154117 / 10 ^ 20 : ℝ) < C13.shannonCapacityC13` is proved in Lean 4.36.0 with Mathlib. Its axioms are `propext`, `Classical.choice` and `Quot.sound`. It does not use `native_decide`, so the Lean kernel checks every table. `adjC13_iff` ties the definition to Mathlib's `SimpleGraph.cycleGraph 13`.

## Credit

VOID, for the changes to the code, `check.py` and the Lean files here. The certificate it starts from is by [Mustafa Ahmed](https://github.com/mustafa-sec/shannon-capacity-c11-c13) (MIT, `LICENSE-ahmed-MIT`), after Inan, Long, Protti, and Pjotr Buys, Sven Polak and Jeroen Zuiddam. The base blocks in `changes.json` are from [Buys, Polak and Zuiddam](https://github.com/spectra-research/shannon-capacity-lean) (Apache-2.0, `LICENSE-bpz-Apache-2.0`), rewritten as numbers. Other tables come from [Zach Sparks' certificate for the 11-cycle](https://github.com/zpsparks2026/falsifai-c11-shannon-capacity). The recursion goes back to Gao ([arXiv:2607.27869](https://arxiv.org/abs/2607.27869)).

<sub>AI tools (Anthropic Claude) were used for the search, the code, the Lean proof and the text.</sub>
