module

public import ErdosSosDigraphs.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace ErdosSosDigraphs.Digraph

variable {U V : Type*}

def induce (T : Digraph U) (A : Set U) : Digraph A where
  Arc a b := T.Arc a b
  loopless a := T.loopless a

theorem oriented_induce {T : Digraph U} (h : T.IsOriented) (A : Set U) :
    (T.induce A).IsOriented := fun a b => h a b

theorem tree_induce {T : Digraph U} (h : T.IsOriented) {A : Set U}
    (ht : (T.underlyingGraph.induce A).IsTree) : (T.induce A).IsOrientedTree :=
  ⟨oriented_induce h _, ht⟩

theorem card_vertices [Fintype U] [DecidableEq U] (T : Digraph U) [DecidableRel T.Arc]
    (hT : T.IsOrientedTree) : Fintype.card U = T.arcCount + 1 := by
  classical
  let A := Finset.univ.filter (fun p : U × U => T.Arc p.1 p.2)
  let B := Finset.univ.filter (fun p : U × U => T.Arc p.2 p.1)
  have ds : Disjoint A B := Finset.disjoint_left.mpr fun p h₁ h₂ =>
    hT.1 _ _ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have eqc : A.card = B.card := by
    apply Finset.card_bij' (fun p _ => p.swap) (fun p _ => p.swap) <;> simp [A,B]
  let de : T.underlyingGraph.Dart ≃ ↥(A ∪ B) := {
    toFun d := ⟨d.toProd, by simpa [A,B,underlyingGraph] using d.adj⟩
    invFun p := ⟨p.val, by
      change T.Arc p.val.1 p.val.2 ∨ T.Arc p.val.2 p.val.1
      simpa only [Finset.mem_union, A, B, Finset.mem_filter,Finset.mem_univ,true_and] using p.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have hd := T.underlyingGraph.dart_card_eq_twice_card_edges
  rw [Fintype.card_congr de,Fintype.card_coe, Finset.card_union_of_disjoint ds,← eqc] at hd
  have ht := hT.2.card_edgeFinset
  change Fintype.card U = A.card + 1
  omega

theorem exists_arc [Fintype U] [DecidableEq U] (T : Digraph U) [DecidableRel T.Arc]
    (ht : 0 < T.arcCount) : ∃ x y, T.Arc x y := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp ht
  exact ⟨p.1,p.2,(Finset.mem_filter.mp hp).2⟩

end ErdosSosDigraphs.Digraph
