module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

@[expose] public section

namespace ErdosSosDigraphs

structure Digraph (V : Type*) where
  Arc : V → V → Prop
  loopless : ∀ v, ¬ Arc v v

namespace Digraph

variable {U V : Type*}

def outDeg [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Arc] (v : V) : ℕ :=
  (Finset.univ.filter (fun w => G.Arc v w)).card

def inDeg [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Arc] (v : V) : ℕ :=
  (Finset.univ.filter (fun u => G.Arc u v)).card

def arcCount [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Arc] : ℕ :=
  (Finset.univ.filter (fun p : V × V => G.Arc p.1 p.2)).card

def IsEulerian [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Arc] : Prop :=
  ∀ v, G.outDeg v = G.inDeg v

def IsOriented (G : Digraph V) : Prop := ∀ u v, G.Arc u v → ¬ G.Arc v u

def underlyingGraph (G : Digraph V) : SimpleGraph V where
  Adj u v := G.Arc u v ∨ G.Arc v u
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun v h => h.elim (G.loopless v) (G.loopless v)⟩

def IsOrientedTree (T : Digraph U) : Prop := T.IsOriented ∧ T.underlyingGraph.IsTree

def IsEmbedding (T : Digraph U) (G : Digraph V) (φ : U ↪ V) : Prop :=
  ∀ u v, T.Arc u v → G.Arc (φ u) (φ v)

noncomputable def embCount [Fintype U] [Fintype V] (T : Digraph U) (G : Digraph V) : ℕ :=
  Nat.card {φ : U ↪ V // T.IsEmbedding G φ}

def Contains (T : Digraph U) (G : Digraph V) : Prop := ∃ φ : U ↪ V, T.IsEmbedding G φ

noncomputable def goodStateCount [Fintype V] (G : Digraph V) (T : Digraph U) (x y : U) : ℕ :=
  Nat.card {p : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V) //
    1 ≤ p.2.val ∧ ∃ φ : U ↪ V, T.IsEmbedding G φ ∧ (p.1.symm (φ x)).val = 0 ∧
      φ y = p.1 p.2 ∧ ∀ z, p.1.symm (φ z) ≤ p.2}

end Digraph
end ErdosSosDigraphs

namespace ErdosSosDigraphs

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

theorem eulerian_erdos_sos (t : ℕ) (ht : 1 ≤ t)
    (T : Digraph U) [DecidableRel T.Arc] (hT : T.IsOrientedTree) (hc : T.arcCount = t)
    (G : Digraph V) [DecidableRel G.Arc] (hG : G.IsEulerian) (hn : 1 ≤ Fintype.card V)
    (hd : (t - 1) * Fintype.card V < G.arcCount) : T.Contains G := by sorry

theorem embedding_count_lower_bound (t : ℕ) (ht : 1 ≤ t)
    (T : Digraph U) [DecidableRel T.Arc] (hT : T.IsOrientedTree) (hc : T.arcCount = t)
    (G : Digraph V) [DecidableRel G.Arc] (hG : G.IsEulerian) (hn : 2 ≤ Fintype.card V) :
    (t : ℤ) * ((G.arcCount : ℤ) - (t - 1 : ℤ) * Fintype.card V) ≤ T.embCount G := by sorry

theorem erdos_sos_undirected (t : ℕ) (ht : 1 ≤ t)
    (T : SimpleGraph U) [DecidableRel T.Adj] (hT : T.IsTree) (hc : T.edgeFinset.card = t)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hn : 1 ≤ Fintype.card V)
    (hd : (t - 1) * Fintype.card V < 2 * H.edgeFinset.card) :
    ∃ φ : U ↪ V, ∀ u v, T.Adj u v → H.Adj (φ u) (φ v) := by sorry

theorem eulerian_erdos_sos_sharp (t k : ℕ) (_ht : 1 ≤ t) (_hk : 1 ≤ k) :
    ∃ G : Digraph (Fin k × Fin t), ∃ _ : DecidableRel G.Arc,
      G.IsEulerian ∧ G.arcCount = (t - 1) * (k * t) ∧
      ∀ (U : Type*) [Fintype U] (T : Digraph U), T.IsOrientedTree →
        Fintype.card U = t + 1 → ¬ T.Contains G := by sorry

theorem rooted_counting_inequality (t : ℕ) (ht : 1 ≤ t)
    (T : Digraph U) [DecidableRel T.Arc] (hT : T.IsOrientedTree) (hc : T.arcCount = t)
    (G : Digraph V) [DecidableRel G.Arc] (hG : G.IsEulerian) (hn : 2 ≤ Fintype.card V)
    (x y : U) (hxy : T.underlyingGraph.Adj x y) :
    ((G.arcCount : ℤ) - (t - 1 : ℤ) * Fintype.card V) *
      (Nat.factorial (Fintype.card V - 1) : ℤ) ≤ G.goodStateCount T x y := by sorry

end ErdosSosDigraphs
