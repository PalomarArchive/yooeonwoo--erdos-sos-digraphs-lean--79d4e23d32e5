module

public import ErdosSosDigraphs.Root
public import ErdosSosDigraphs.Gluing

@[expose] public section
namespace ErdosSosDigraphs.States
open Digraph
variable {U V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

omit [Fintype V] [DecidableEq V] in
private theorem restrict_support (T : Digraph U) (G : Digraph V) {A : Set U}
    {x y : U} (hx : x ∈ A) (hy : y ∈ A) {a b : V} {X : Set V}
    (h : supports T G x y a b X) :
    supports (T.induce A) G ⟨x,hx⟩ ⟨y,hy⟩ a b X := by
  obtain ⟨φ,hφ,hx,hy,hr⟩ := h
  exact ⟨(Function.Embedding.subtype _).trans φ,fun u v => hφ u v,hx,hy,fun v => hr v⟩

omit [Fintype V] in
theorem join_support (T : Digraph U) (G : Digraph V) {A B : Set U}
    {x y : U} (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B)
    (cover : ∀ w, w ∈ A ∨ w ∈ B) (overlap : ∀ i ∈ A, i ∈ B → i = x ∨ i = y)
    (edges : ∀ i j, T.Arc i j → (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B))
    {a b : V} {X Y : Finset V} (hXY : Disjoint X Y)
    (h₁ : supports (T.induce A) G ⟨x,hxA⟩ ⟨y,hyA⟩ a b (insert a (insert b (X : Set V))))
    (h₂ : supports (T.induce B) G ⟨x,hxB⟩ ⟨y,hyB⟩ a b (insert a (insert b (Y : Set V)))) :
    supports T G x y a b (insert a (insert b ((X ∪ Y : Finset V) : Set V))) := by
  classical
  obtain ⟨f,hf,hfx,hfy,hX⟩ := h₁
  obtain ⟨g,hg,hgx,hgy,hY⟩ := h₂
  have agree (i : U) (ha : i ∈ A) (hb : i ∈ B) : f ⟨i,ha⟩ = g ⟨i,hb⟩ := by
    rcases overlap i ha hb with rfl | rfl
    · exact hfx.trans hgx.symm
    · exact hfy.trans hgy.symm
  have cross (i : A) (j : B) (eq : f i = g j) : i.val = j.val := by
    rcases hX i with h | h | h
    · have h₁ := f.injective (h.trans hfx.symm)
      have h₂ := g.injective (eq.symm.trans (h.trans hgx.symm))
      exact (congrArg Subtype.val h₁).trans (congrArg Subtype.val h₂).symm
    · have h₁ := f.injective (h.trans hfy.symm)
      have h₂ := g.injective (eq.symm.trans (h.trans hgy.symm))
      exact (congrArg Subtype.val h₁).trans (congrArg Subtype.val h₂).symm
    · rcases hY j with k | k | k
      · exact (congrArg Subtype.val (f.injective (eq.trans (k.trans hfx.symm)))).trans
          (congrArg Subtype.val (g.injective (k.trans hgx.symm))).symm
      · exact (congrArg Subtype.val (f.injective (eq.trans (k.trans hfy.symm)))).trans
          (congrArg Subtype.val (g.injective (k.trans hgy.symm))).symm
      · exact (Finset.disjoint_left.mp hXY h (eq ▸ k)).elim
  let ψ (v : U) := if h : v ∈ A then f ⟨v,h⟩ else g ⟨v,(cover v).resolve_left h⟩
  have ha (i : U) (hi : i ∈ A) : ψ i = f ⟨i,hi⟩ := dite_eq_left hi
  have hb (i : U) (hi : i ∈ B) : ψ i = g ⟨i,hi⟩ := by
    by_cases h : i ∈ A
    · exact (ha i h).trans (agree i h hi)
    · exact dite_eq_right h
  have inj : Function.Injective ψ := by
    intro i j eq
    rcases cover i with hi | hi <;> rcases cover j with hj | hj
    · exact congrArg Subtype.val (f.injective ((ha i hi).symm.trans (eq.trans (ha j hj))))
    · exact cross _ _ ((ha i hi).symm.trans (eq.trans (hb j hj)))
    · exact (cross _ _ ((ha j hj).symm.trans (eq.symm.trans (hb i hi)))).symm
    · exact congrArg Subtype.val (g.injective ((hb i hi).symm.trans (eq.trans (hb j hj))))
  refine ⟨⟨ψ,inj⟩,?_,(ha _ hxA).trans hfx,(ha _ hyA).trans hfy,?_⟩
  · intro i j hij
    change G.Arc (ψ i) (ψ j)
    rcases edges i j hij with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · rw [ha i hi,ha j hj]
      exact hf _ _ hij
    · rw [hb i hi,hb j hj]
      exact hg _ _ hij
  · intro i
    change ψ i ∈ _
    rcases cover i with hi | hi
    · rw [ha i hi]
      exact Set.insert_subset_insert (Set.insert_subset_insert (Finset.coe_subset.mpr Finset.subset_union_left)) (hX _)
    · rw [hb i hi]
      exact Set.insert_subset_insert (Set.insert_subset_insert (Finset.coe_subset.mpr Finset.subset_union_right)) (hY _)

theorem join_step (T : Digraph U) (hT : T.IsOrientedTree) (G : Digraph V) [DecidableRel G.Arc]
    (hG : G.IsEulerian) {A B : Set U}
    {x y : U} (xy : T.underlyingGraph.Adj x y)
    (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B)
    (cover : ∀ w, w ∈ A ∨ w ∈ B) (overlap : ∀ i ∈ A, i ∈ B → i = x ∨ i = y)
    (edges : ∀ i j, T.Arc i j → (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B)) :
    G.goodStateCount (T.induce A) ⟨x,hxA⟩ ⟨y,hyA⟩ +
      G.goodStateCount (T.induce B) ⟨x,hxB⟩ ⟨y,hyB⟩ ≤
      G.arcCount * (Fintype.card V - 1).factorial + G.goodStateCount T x y := by
  classical
  rw [count_eq_sum _ _ (fun e => xy.ne (congrArg Subtype.val e)),
    count_eq_sum _ _ (fun e => xy.ne (congrArg Subtype.val e)),
    count_eq_sum _ _ xy.ne, ← fit_sum T hT.1 G hG x y xy, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  by_cases h : fits T G x y a b
  · rw [ite_eq_left h]
    have hab : a ≠ b := by rintro rfl; exact G.loopless _ (xy.elim h.1 h.2)
    rw [fiber_eq_cuts _ _ _ _ hab,fiber_eq_cuts _ _ _ _ hab,fiber_eq_cuts _ _ _ _ hab]
    apply prefix_glue
    · exact fun _ => restrict_support T G hxA hyA
    · exact fun _ _ ds => join_support T G hxA hyA hxB hyB cover overlap edges ds
  · rw [ite_eq_right h, fiber_zero (T := T.induce A) (x := ⟨x,hxA⟩) (y := ⟨y,hyA⟩) h,
      fiber_zero (T := T.induce B) (x := ⟨x,hxB⟩) (y := ⟨y,hyB⟩) h]
    omega

end ErdosSosDigraphs.States
