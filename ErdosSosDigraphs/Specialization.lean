module

public import ErdosSosDigraphs.Trees

@[expose] public section
namespace ErdosSosDigraphs
namespace Specialization

variable {U V : Type*} [Fintype U] [Fintype V]

noncomputable def orient (T : SimpleGraph U) : Digraph U where
  Arc x y := T.Adj x y ∧ Fintype.equivFin U x < Fintype.equivFin U y
  loopless _ h := lt_irrefl _ h.2

theorem underlying_orient (T : SimpleGraph U) : (orient T).underlyingGraph = T := by
  ext x y
  change (T.Adj x y ∧ _ < _ ∨ T.Adj y x ∧ _ < _) ↔ T.Adj x y
  constructor
  · exact fun h => h.elim And.left (fun h => h.1.symm)
  · intro h
    rcases lt_or_gt_of_ne ((Fintype.equivFin U).injective.ne h.ne) with hl | hr
    · exact Or.inl ⟨h,hl⟩
    · exact Or.inr ⟨h.symm,hr⟩

theorem oriented_tree (T : SimpleGraph U) (h : T.IsTree) : (orient T).IsOrientedTree :=
  ⟨fun _ _ a b => (not_lt_of_gt a.2) b.2, by rwa [underlying_orient]⟩

def double (H : SimpleGraph V) : Digraph V where
  Arc := H.Adj
  loopless _ := H.irrefl

theorem double_eulerian [DecidableEq V] (H : SimpleGraph V) [DecidableRel (double H).Arc] :
    (double H).IsEulerian := by
  intro v
  apply congrArg Finset.card
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ,true_and]
  exact H.adj_comm _ _

theorem double_card [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableRel (double H).Arc] : (double H).arcCount = 2 * H.edgeFinset.card := by
  classical
  let S := Finset.univ.filter (fun p : V × V => (double H).Arc p.1 p.2)
  let e : H.Dart ≃ ↥S := {
    toFun d := ⟨d.toProd,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.adj⟩⟩
    invFun p := ⟨p.val,(Finset.mem_filter.mp p.property).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  change S.card = _
  rw [← Fintype.card_coe, ← Fintype.card_congr e, H.dart_card_eq_twice_card_edges]

end Specialization
end ErdosSosDigraphs
