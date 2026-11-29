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
