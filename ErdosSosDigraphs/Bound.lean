module

public import ErdosSosDigraphs.Join

@[expose] public section
namespace ErdosSosDigraphs.States

open Digraph SimpleGraph
universe u v
variable {V : Type v} [Fintype V] [DecidableEq V]

private theorem bound_aux (G : Digraph V) [DecidableRel G.Arc] (hG : G.IsEulerian)
    (hn : 0 < Fintype.card V) (N : ℕ) :
    ∀ (U : Type u) [Fintype U] (T : Digraph U), T.IsOrientedTree → Fintype.card U = N →
      ∀ x y : U, T.underlyingGraph.Adj x y →
        G.arcCount * (Fintype.card V - 1).factorial ≤
          G.goodStateCount T x y + (N - 2) * (Fintype.card V).factorial := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro U _ T hT hc x y xy
    classical
    have htwo : 2 ≤ N := by
      rw [← hc]
      exact Fintype.one_lt_card_iff.mpr ⟨x,y,xy.ne⟩
    by_cases h₂ : N = 2
    · rw [h₂, base_count T hT (hc.trans h₂) G hG x y xy]
      simp
    have hthree : 3 ≤ N := by omega
    have pendant (u z : U) (uz : T.underlyingGraph.Adj u z)
        (only : ∀ w, T.underlyingGraph.Adj z w → w = u) :
        G.arcCount * (Fintype.card V - 1).factorial ≤
          G.goodStateCount T u z + (N - 2) * (Fintype.card V).factorial := by
      let A : Set U := {z}ᶜ
      let u' : A := ⟨u,uz.ne⟩
      have deg : T.underlyingGraph.degree z = 1 :=
        degree_eq_one_iff_existsUnique_adj.mpr ⟨u,uz.symm,only⟩
      have htA : (T.underlyingGraph.induce A).IsTree :=
        ⟨hT.2.connected.induce_compl_singleton_of_degree_eq_one deg,hT.2.isAcyclic.induce A⟩
      have cA : Fintype.card A = N - 1 := by
        simp only [A,Fintype.card_compl_set,Fintype.card_unique,hc]
      have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w,hw⟩ := htA.connected.preconnected.exists_adj_of_nontrivial u'
      have hleaf := leaf_step T hT G hG hn z u uz.symm only w hw
      have hi := ih (N-1) (by omega) A (T.induce A) (tree_induce hT.1 htA) cA u' w hw
      have coeff : N - 2 = (N - 1 - 2) + 1 := by omega
      rw [coeff, Nat.add_mul, Nat.one_mul]
      change G.goodStateCount (T.induce A) u' w ≤ _ at hleaf
      omega
    by_cases ly : ∀ w, T.underlyingGraph.Adj y w → w = x
    · exact pendant x y xy ly
    by_cases lx : ∀ w, T.underlyingGraph.Adj x w → w = y
    · rw [flip T G xy.ne]
      exact pendant y x xy.symm lx
    push Not at lx ly
    obtain ⟨l,xl,ly'⟩ := lx
    obtain ⟨r,yr,rx⟩ := ly
    obtain ⟨S,hx,hy,treeS,treeC,sep⟩ :=
      Auxiliary.tree_edge_partition T.underlyingGraph hT.2 x y xy
    let A : Set U := S ∪ {y}
    let B : Set U := Sᶜ ∪ {x}
    have xA : x ∈ A := Or.inl hx
    have yA : y ∈ A := Or.inr rfl
    have xB : x ∈ B := Or.inr rfl
    have yB : y ∈ B := Or.inl hy
    have htA : (T.underlyingGraph.induce A).IsTree := ⟨connected_induce_union
      treeS.connected.preconnected Preconnected.of_subsingleton hx (Set.mem_singleton y) xy,
      hT.2.isAcyclic.induce A⟩
    have htB : (T.underlyingGraph.induce B).IsTree := ⟨connected_induce_union
      treeC.connected.preconnected Preconnected.of_subsingleton hy (Set.mem_singleton x) xy.symm,
      hT.2.isAcyclic.induce B⟩
    have hl : l ∈ S := by by_contra h; exact ly' (sep x hx l h xl).2
    have hr : r ∉ S := fun h => rx (sep r h y hy yr.symm).1
    have ltA : A.ncard < Nat.card U := Set.ncard_lt_card (by
      intro he
      have h : r ∈ A := he ▸ Set.mem_univ r
      exact h.elim hr (fun he => yr.ne.symm he))
    have ltB : B.ncard < Nat.card U := Set.ncard_lt_card (by
      intro he
      have h : l ∈ B := he ▸ Set.mem_univ l
      exact h.elim (fun h => h hl) (fun he => xl.ne.symm he))
    have cs : A.ncard + B.ncard = Nat.card U + 2 := by
      rw [show A = insert y S from Set.union_singleton, show B = insert x Sᶜ from Set.union_singleton,
        Set.ncard_insert_of_notMem hy,Set.ncard_insert_of_notMem (by simpa using hx)]
      have := Set.ncard_add_ncard_compl S
      omega
    change Nat.card A < Nat.card U at ltA
    change Nat.card B < Nat.card U at ltB
    change Nat.card A + Nat.card B = Nat.card U + 2 at cs
    simp only [Nat.card_eq_fintype_card,hc] at ltA ltB cs
    have hA2 : 2 ≤ Fintype.card A := Fintype.one_lt_card_iff.mpr
      ⟨⟨x,xA⟩,⟨y,yA⟩,fun he => xy.ne (congrArg Subtype.val he)⟩
    have hB2 : 2 ≤ Fintype.card B := Fintype.one_lt_card_iff.mpr
      ⟨⟨x,xB⟩,⟨y,yB⟩,fun he => xy.ne (congrArg Subtype.val he)⟩
    have hiA := ih _ ltA A (T.induce A) (tree_induce hT.1 htA) rfl ⟨x,xA⟩ ⟨y,yA⟩ xy
    have hiB := ih _ ltB B (T.induce B) (tree_induce hT.1 htB) rfl ⟨x,xB⟩ ⟨y,yB⟩ xy
    have hj := join_step T hT G hG xy xA yA xB yB (fun w => by
      by_cases h : w ∈ S
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)) (fun i hi h => by
      rcases hi with hi | hi <;> rcases h with h | h
      · exact (h hi).elim
      · exact Or.inl h
      · exact Or.inr hi
      · exact Or.inr hi) (fun i j hij => by
      by_cases hi : i ∈ S <;> by_cases h' : j ∈ S
      · exact Or.inl ⟨Or.inl hi,Or.inl h'⟩
      · exact Or.inl ⟨Or.inl hi,Or.inr (sep i hi j h' (Or.inl hij)).2⟩
      · exact Or.inl ⟨Or.inr (sep j h' i hi (Or.inr hij)).2,Or.inl h'⟩
      · exact Or.inr ⟨Or.inl hi,Or.inl h'⟩)
    have co : N - 2 = (Fintype.card A - 2) + (Fintype.card B - 2) := by omega
    rw [co,Nat.add_mul]
    omega

theorem rooted_bound {U : Type*} [Fintype U] [DecidableEq U]
    (t : ℕ) (ht : 1 ≤ t) (T : Digraph U) [DecidableRel T.Arc]
    (hT : T.IsOrientedTree) (hc : T.arcCount = t)
    (G : Digraph V) [DecidableRel G.Arc] (hG : G.IsEulerian) (hn : 0 < Fintype.card V)
    (x y : U) (xy : T.underlyingGraph.Adj x y) :
    ((G.arcCount : ℤ) - (t - 1 : ℤ) * Fintype.card V) *
      (Nat.factorial (Fintype.card V - 1) : ℤ) ≤ G.goodStateCount T x y := by
  have hv := T.card_vertices hT
  rw [hc] at hv
  have hb := bound_aux G hG hn (t+1) U T hT hv x y xy
  have eq : t + 1 - 2 = t - 1 := by omega
  rw [eq] at hb
  have hf := Nat.factorial_succ (Fintype.card V - 1)
  rw [Nat.sub_add_cancel hn] at hf
  rw [hf] at hb
  have hi : (G.arcCount : ℤ) * (Nat.factorial (Fintype.card V - 1) : ℤ) ≤
      (G.goodStateCount T x y : ℤ) + (t - 1 : ℤ) * (Fintype.card V * (Nat.factorial (Fintype.card V - 1) : ℤ)) := by
    exact_mod_cast (show _ from hb)
  linarith only [hi]

end ErdosSosDigraphs.States
