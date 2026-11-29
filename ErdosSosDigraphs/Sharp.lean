module

public import ErdosSosDigraphs.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace ErdosSosDigraphs

theorem Digraph.arcCount_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Arc] : G.arcCount = ∑ v, G.outDeg v := by
  simp only [Digraph.arcCount, Digraph.outDeg, Finset.card_filter, Fintype.sum_prod_type]

private def cliques (k t : ℕ) : Digraph (Fin k × Fin t) where
  Arc a b := a.1 = b.1 ∧ a.2 ≠ b.2
  loopless _ h := h.2 rfl

private instance (k t : ℕ) : DecidableRel (cliques k t).Arc :=
  fun a b => inferInstanceAs (Decidable (a.1 = b.1 ∧ a.2 ≠ b.2))

theorem sharp (t k : ℕ) :
    ∃ G : Digraph (Fin k × Fin t), ∃ _ : DecidableRel G.Arc,
      G.IsEulerian ∧ G.arcCount = (t - 1) * (k * t) ∧
      ∀ (U : Type*) [Fintype U] (T : Digraph U), T.IsOrientedTree →
        Fintype.card U = t + 1 → ¬ T.Contains G := by
  let G := cliques k t
  refine ⟨G, inferInstanceAs (DecidableRel (cliques k t).Arc), ?_, ?_, ?_⟩
  · intro v
    apply congrArg Finset.card
    ext w
    simp [G, cliques, eq_comm]
  · have deg (v : Fin k × Fin t) : G.outDeg v = t - 1 := by
      have sets : (Finset.univ.filter (fun w => G.Arc v w)) =
          ({v.1} : Finset _) ×ˢ (Finset.univ.erase v.2) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton, Finset.mem_erase, and_true, G, cliques]
        exact and_congr eq_comm ne_comm
      simp [Digraph.outDeg, sets]
    simp [Digraph.arcCount_eq_sum, deg, Nat.mul_comm]
  · intro U _ T hT hcard h
    obtain ⟨f,hf⟩ := h
    have same {x y : U} (p : T.underlyingGraph.Walk x y) : (f x).1 = (f y).1 := by
      induction p with
      | nil => rfl
      | cons h _ ih =>
        apply Eq.trans _ ih
        rcases h with h | h
        · exact (hf _ _ h).1
        · exact (hf _ _ h).1.symm
    have hinj : Function.Injective (fun x => (f x).2) := by
      intro x y h
      obtain ⟨p⟩ := hT.2.connected.preconnected x y
      exact f.injective (Prod.ext (same p) h)
    have hc := Fintype.card_le_of_injective _ hinj
    simp [hcard] at hc

end ErdosSosDigraphs
