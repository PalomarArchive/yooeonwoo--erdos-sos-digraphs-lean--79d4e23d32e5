module

public import ErdosSosDigraphs.States
public import ErdosSosDigraphs.Trees

@[expose] public section

namespace ErdosSosDigraphs.States

open Digraph Prefix
variable {U V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

def fits (T : Digraph U) (G : Digraph V) (u w : U) (a b : V) : Prop :=
  (T.Arc u w → G.Arc a b) ∧ (T.Arc w u → G.Arc b a)

theorem fit_neighbors (T : Digraph U) (hT : T.IsOriented) (G : Digraph V)
    [DecidableRel G.Arc] (hG : G.IsEulerian) {u w : U} (hw : T.underlyingGraph.Adj u w) (a : V) :
    (Finset.univ.filter (fits T G u w a)).card = G.outDeg a := by
  classical
  rcases hw with h | h
  · unfold outDeg
    congr 1
    ext b
    simp [fits,h,hT _ _ h]
  · rw [hG]
    unfold inDeg
    congr 1
    ext b
    simp [fits,h,hT _ _ h]

theorem leaf_step (T : Digraph U) (hT : T.IsOrientedTree) (G : Digraph V)
    [DecidableRel G.Arc] (hG : G.IsEulerian) (hn : 0 < Fintype.card V)
    (z u : U) (hzu : T.underlyingGraph.Adj z u)
    (leaf : ∀ w, T.underlyingGraph.Adj z w → w = u)
    (w : ({z}ᶜ : Set U)) (hw : T.underlyingGraph.Adj u w) :
    G.goodStateCount (T.induce {z}ᶜ) ⟨u,hzu.ne.symm⟩ w ≤
      G.goodStateCount T u z + (Fintype.card V).factorial := by
  classical
  let A : Set U := {z}ᶜ
  let S := T.induce A
  let u' : A := ⟨u,hzu.ne.symm⟩
  rw [count_eq_sum _ _ (show u' ≠ w from fun h => hw.ne (congrArg Subtype.val h)),
    count_eq_sum _ _ hzu.ne.symm, ← sum_first hn, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  let D := Finset.univ.erase a
  let I := Finset.univ.filter (fits T G u w a)
  let J := Finset.univ.filter (fits T G u z a)
  let F (X : Set V) := ∃ φ : A ↪ V, S.IsEmbedding G φ ∧ φ u' = a ∧
    ∀ v, φ v ∈ insert a X
  have mono : Monotone F := by
    rintro X Y h ⟨φ,hφ,hu,hr⟩
    exact ⟨φ,hφ,hu, fun v => Set.insert_subset_insert h (hr v)⟩
  have sub {w : U} (hedge : T.underlyingGraph.Adj u w) :
      Finset.univ.filter (fits T G u w a) ⊆ D := by
    intro b hb
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    have f := (Finset.mem_filter.mp hb).2
    exact G.loopless _ (hedge.elim f.1 f.2)
  have eqc : I.card = J.card := (fit_neighbors T hT.1 G hG hw a).trans
    (fit_neighbors T hT.1 G hG hzu.symm a).symm
  have bal := balanced D I J (first a) (sub hw) (sub hzu.symm) eqc (by
    intro b hb c hc π hπ
    simpa [first, Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase hb).symm
      (Finset.ne_of_mem_erase hc).symm] using hπ) F mono
  have upper (b : V) : fiber S G u' w a b ≤
      (if b ∈ I then ((first a).filter (fun π => F (through π b))).card else 0) := by
    unfold fiber
    by_cases hb : b ∈ I
    · rw [ite_eq_left hb]
      apply Finset.card_le_card
      intro π hπ
      obtain ⟨h₁,φ,hφ,hu,_,hv⟩ := Finset.mem_filter.mp hπ
      exact Finset.mem_filter.mpr ⟨h₁,φ,hφ,hu,fun v => Or.inr (hv v)⟩
    · rw [ite_eq_right hb]
      apply Nat.le_zero.mpr
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_false_of_mem
      rintro π _ ⟨φ,hφ,hu,hb',_⟩
      apply hb
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hu,← hb']
      exact ⟨hφ u' w,hφ w u'⟩
  have lower (b : V) (hb : b ∈ J) :
      ((first a).filter (fun π => F (before π b))).card ≤ fiber T G u z a b := by
    apply Finset.card_le_card
    intro π hπ
    obtain ⟨h₁,φ,hφ,hu,hr⟩ := Finset.mem_filter.mp hπ
    have hba := Finset.ne_of_mem_erase (sub hzu.symm hb)
    have f := (Finset.mem_filter.mp hb).2
    have fresh (v : A) : φ v ≠ b := by
      intro he
      rcases hr v with h | h
      · exact hba (he.symm.trans h)
      · exact lt_irrefl (π b) (he ▸ h)
    let ψ (v : U) := if h : v = z then b else φ ⟨v,h⟩
    have eψ (v : A) : ψ v = φ v := dite_eq_right v.property
    have ez : ψ z = b := dite_eq_left rfl
    have inj : Function.Injective ψ := by
      intro i j hij
      by_cases hi : i = z <;> by_cases hj : j = z
      · exact hi.trans hj.symm
      · subst i; exact (fresh ⟨j,hj⟩ ((eψ ⟨j,hj⟩).symm.trans (hij.symm.trans ez))).elim
      · subst j; exact (fresh ⟨i,hi⟩ ((eψ ⟨i,hi⟩).symm.trans (hij.trans ez))).elim
      · exact congrArg Subtype.val (φ.injective ((eψ ⟨i,hi⟩).symm.trans (hij.trans (eψ ⟨j,hj⟩))))
    have eu : ψ u = a := (eψ u').trans hu
    refine Finset.mem_filter.mpr ⟨h₁,⟨ψ,inj⟩,?_,eu,ez,?_⟩
    · intro i j hij
      change G.Arc (ψ i) (ψ j)
      by_cases hi : i = z <;> by_cases hj : j = z
      · exact (T.loopless _ (hi ▸ hj ▸ hij)).elim
      · subst i
        have he := leaf j (Or.inl hij)
        subst j
        rw [ez,eu]
        exact f.2 hij
      · subst j
        have he := leaf i (Or.inr hij)
        subst i
        rw [ez,eu]
        exact f.1 hij
      · rw [eψ ⟨i,hi⟩,eψ ⟨j,hj⟩]
        exact hφ ⟨i,hi⟩ ⟨j,hj⟩ hij
    · intro i
      change π (ψ i) ≤ π b
      by_cases hi : i = z
      · simp [hi,ez]
      · rw [eψ ⟨i,hi⟩]
        rcases hr ⟨i,hi⟩ with he | he
        · rw [he]
          exact Fin.le_def.mpr (by rw [(Finset.mem_filter.mp h₁).2]; omega)
        · exact (show π _ < π b from he).le
  have ub := Finset.sum_le_sum (s := Finset.univ) (fun b _ => upper b)
  rw [← Finset.sum_filter] at ub
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter] at ub
  have lb := (Finset.sum_le_sum lower).trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
  exact ub.trans (bal.trans (Nat.add_le_add_right lb _))

end ErdosSosDigraphs.States
