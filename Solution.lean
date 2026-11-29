module

public import ErdosSosDigraphs.Bound
public import ErdosSosDigraphs.Counting
public import ErdosSosDigraphs.Specialization

public section

namespace ErdosSosDigraphs

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

theorem rooted_counting_inequality (t : ℕ) (ht : 1 ≤ t)
    (T : Digraph U) [DecidableRel T.Arc] (hT : T.IsOrientedTree) (hc : T.arcCount = t)
    (G : Digraph V) [DecidableRel G.Arc] (hG : G.IsEulerian) (hn : 2 ≤ Fintype.card V)
    (x y : U) (hxy : T.underlyingGraph.Adj x y) :
    ((G.arcCount : ℤ) - (t - 1 : ℤ) * Fintype.card V) *
      (Nat.factorial (Fintype.card V - 1) : ℤ) ≤ G.goodStateCount T x y :=
  States.rooted_bound t ht T hT hc G hG (by omega) x y hxy

theorem eulerian_erdos_sos (t : ℕ) (ht : 1 ≤ t)
    (T : Digraph U) [DecidableRel T.Arc] (hT : T.IsOrientedTree) (hc : T.arcCount = t)
    (G : Digraph V) [DecidableRel G.Arc] (hG : G.IsEulerian) (hn : 1 ≤ Fintype.card V)
    (hd : (t - 1) * Fintype.card V < G.arcCount) : T.Contains G := by
  obtain ⟨x,y,xy⟩ := T.exists_arc (by omega)
  have hroot := States.rooted_bound t ht T hT hc G hG hn x y (Or.inl xy)
  have hd' : (t - 1 : ℤ) * Fintype.card V < G.arcCount := by exact_mod_cast hd
  have hp : 0 < (G.goodStateCount T x y : ℤ) :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hd') (by exact_mod_cast Nat.factorial_pos _)) hroot
  have hpos : 0 < G.goodStateCount T x y := by exact_mod_cast hp
  classical
  unfold Digraph.goodStateCount at hpos
  rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff] at hpos
  obtain ⟨⟨_,_,φ,hφ,_,_,_⟩⟩ := hpos
  exact ⟨φ,hφ⟩

theorem embedding_count_lower_bound (t : ℕ) (ht : 1 ≤ t)
    (T : Digraph U) [DecidableRel T.Arc] (hT : T.IsOrientedTree) (hc : T.arcCount = t)
    (G : Digraph V) [DecidableRel G.Arc] (hG : G.IsEulerian) (hn : 2 ≤ Fintype.card V) :
    (t : ℤ) * ((G.arcCount : ℤ) - (t - 1 : ℤ) * Fintype.card V) ≤ T.embCount G := by
  obtain ⟨x,y,xy⟩ := T.exists_arc (by omega)
  have hadj : T.underlyingGraph.Adj x y := Or.inl xy
  have hr := rooted_counting_inequality t ht T hT hc G hG hn x y hadj
  have hw := States.count_witnesses T G x y hadj.ne
  rw [T.card_vertices hT,hc,Nat.add_sub_cancel] at hw
  have hf : (0 : ℤ) < (Nat.factorial (Fintype.card V - 1) : ℤ) := by positivity
  apply (mul_le_mul_iff_left₀ hf).mp
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left hr (by positivity))
  exact_mod_cast hw

theorem erdos_sos_undirected (t : ℕ) (ht : 1 ≤ t)
    (T : SimpleGraph U) [DecidableRel T.Adj] (hT : T.IsTree) (hc : T.edgeFinset.card = t)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hn : 1 ≤ Fintype.card V)
    (hd : (t - 1) * Fintype.card V < 2 * H.edgeFinset.card) :
    ∃ φ : U ↪ V, ∀ u v, T.Adj u v → H.Adj (φ u) (φ v) := by
  classical
  let D := Specialization.orient T
  let G := Specialization.double H
  have tree : D.IsOrientedTree := Specialization.oriented_tree T hT
  have et : D.arcCount = t := by
    have a := D.card_vertices tree
    have b := hT.card_edgeFinset
    omega
  have count : G.arcCount = 2 * H.edgeFinset.card := Specialization.double_card H
  obtain ⟨φ,hφ⟩ := eulerian_erdos_sos t ht D tree et G (Specialization.double_eulerian H)
    hn (by rwa [count])
  refine ⟨φ,fun u v h => ?_⟩
  have h' : D.underlyingGraph.Adj u v := by rwa [Specialization.underlying_orient]
  exact h'.elim (hφ u v) (fun e => (show H.Adj (φ v) (φ u) from hφ v u e).symm)

theorem eulerian_erdos_sos_sharp (t k : ℕ) (_ht : 1 ≤ t) (_hk : 1 ≤ k) :
    ∃ G : Digraph (Fin k × Fin t), ∃ _ : DecidableRel G.Arc,
      G.IsEulerian ∧ G.arcCount = (t - 1) * (k * t) ∧
      ∀ (U : Type*) [Fintype U] (T : Digraph U), T.IsOrientedTree →
        Fintype.card U = t + 1 → ¬ T.Contains G := sharp t k

end ErdosSosDigraphs
