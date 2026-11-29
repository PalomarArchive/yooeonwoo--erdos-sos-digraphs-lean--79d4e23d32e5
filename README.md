# Erdős–Sós for digraphs in Lean 4

A finite Eulerian digraph with more than `(t − 1)n` arcs contains every orientation of every tree with `t ≥ 1` edges. The strict inequality is sharp. Replacing each edge of a simple graph by its two opposite arcs gives the classical undirected Erdős–Sós theorem with its strict average-degree threshold.

Lean checks the following five declarations in the namespace `ErdosSosDigraphs`. The source labels and numbering refer to Mubayi and Verstraete’s arXiv v1. [Paper](https://arxiv.org/html/2609.10987v1)

| Declaration | Paper | Statement |
| --- | --- | --- |
| `eulerian_erdos_sos` | Theorem 2.2, `thm:main` | For an Eulerian host on `n ≥ 1` vertices with `m > (t − 1)n` arcs, the prescribed oriented tree embeds. |
| `rooted_counting_inequality` | Theorem 7.2, `thm:rooted` | For either ordering of a tree edge’s endpoints and `n ≥ 2`, the number of good marked states is at least `(m − (t − 1)n)(n − 1)!`. |
| `embedding_count_lower_bound` | Proposition 7.3, `prop:embeddings` | For `n ≥ 2`, there are at least `t(m − (t − 1)n)` injective arc-preserving maps. The inequality uses integer subtraction and applies at every density. |
| `eulerian_erdos_sos_sharp` | Section 2, sharpness example | For each positive `k,t`, the disjoint union of `k` bidirected cliques of order `t` has `(t − 1)kt` arcs and excludes every oriented tree of order `t + 1`. |
| `erdos_sos_undirected` | Section 8.1 | Given a simple graph with `2|E| > (t − 1)n`, every prescribed tree with `t` edges admits an injective adjacency-preserving map into it. |

## Definitions

| Lean name | Meaning |
| --- | --- |
| `Digraph`, `Arc`, `loopless` | A binary relation on vertices with no loops. Opposite arcs can coexist. |
| `outDeg`, `inDeg`, `arcCount` | Finite counts of out-neighbors, in-neighbors and ordered arcs. |
| `IsEulerian` | Outdegree equals indegree at each vertex, including in disconnected hosts. |
| `IsOriented`, `underlyingGraph`, `IsOrientedTree` | An orientation excludes opposite arcs. The underlying graph joins two vertices if either arc exists. An oriented tree also has a tree as its underlying graph. |
| `IsEmbedding`, `Contains`, `embCount` | An embedding is an injective map preserving every arc. Containment asks for such a map. The count distinguishes maps related by tree automorphisms. |
| `goodStateCount` | Counts permutation–mark pairs. The first entry is the image of the first root endpoint, the marked entry is the image of the second, and the prefix through the mark contains the whole image. Multiple witnesses contribute one state. |

## Proof

The proof counts states associated with a distinguished edge. A single tree edge admits exactly `m(n − 1)!` states. At a pendant edge, removing a leaf costs at most `n!` states. For an interior edge, deleting the edge gives two branches. Rotating the first qualifying prefix in a permutation yields the injection needed to glue their embeddings. Induction on the number of tree vertices then gives the rooted bound. [Induction](ErdosSosDigraphs/Bound.lean) · [Leaf extension](ErdosSosDigraphs/Leaf.lean) · [Gluing](ErdosSosDigraphs/Gluing.lean)

The balanced-prefix estimate has a finite proof. Swapping two labels sends the open prefix at one label into the closed prefix at the other. This pairs contributions from the complements of two equally large neighbor sets. Along each ranking, an increasing family can change from false to true at most once. Summing these two observations gives the bound used in the leaf step. [Balanced prefixes](ErdosSosDigraphs/Balance.lean)

For a fixed embedding and first root image, swapping the images of two other tree vertices exchanges their roles as the last image. Counting the possible last vertices gives the factor `t` in the embedding bound. The undirected result orients the target tree by a finite vertex order and embeds it in the doubled host. [Counting witnesses](ErdosSosDigraphs/Counting.lean) · [Undirected specialization](ErdosSosDigraphs/Specialization.lean) · [Public theorems](Solution.lean)

## Verification

The toolchain is Lean `v4.35.0-rc2` with the matching Mathlib release. `Challenge.lean` begins with the shared definitions and includes five statement placeholders. The proofs in `Solution.lean` import the library directly. The comparator configuration names the five theorems, the `Arc` projection, and every shared `def`. Lean represents `Digraph` as an inductive type and its `loopless` proof projection as a theorem. The full structure declaration is byte-identical in both entry points.

```sh
lake build
python3 -c 'import json; print("import Solution"); print("\n".join("#print axioms " + n for n in json.load(open("comparator.json"))["theorem_names"]))' | lake env lean --stdin
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake env leanchecker Solution
lake comparator --inadvisably-no-sandbox
```

The local verification transcript is in `.lake/verification.txt`. The axiom allowlist is `propext`, `Quot.sound`, and `Classical.choice`.

## References

- Dhruv Mubayi and Jacques Verstraete, *Erdős-Sós for digraphs*, arXiv:2609.10987v1, 10 September 2026. [Paper and metadata](https://arxiv.org/abs/2609.10987)
- The first-prefix uniqueness proof and the undirected tree edge-partition proof in `Auxiliary.lean` are adapted from the Lean formalization of Erdős problem 548. The upstream project credits Tom Adamczewski and Epoch AI. [Upstream source at the imported revision](https://github.com/tadamcz/erdos548/blob/4d1fc53e731c1bf68538543c47634ee761459ee9/Erdos548/Resolutions/Erdos548_192usd_21h.lean) · [Notice](NOTICE)
