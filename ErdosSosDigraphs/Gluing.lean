module

public import ErdosSosDigraphs.Words
public import ErdosSosDigraphs.Auxiliary

@[expose] public section

namespace ErdosSosDigraphs.States

variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

noncomputable def cuts (a b : V) (A : Finset V → Prop) : Finset (Ranking V) :=
  (first a).filter fun π => ∃ l r, word π = a :: (l ++ b :: r) ∧ A l.toFinset

omit [Fintype V] [DecidableEq V] in
private theorem min_prefix {P : List V → Prop} {l : List V} (hl : P l) :
    ∃ r s, l = r ++ s ∧ Auxiliary.FirstPrefix P r := by
  classical
  have ex : ∃ j, j ≤ l.length ∧ P (l.take j) := ⟨l.length,le_rfl,by simpa⟩
  let j := Nat.find ex
  have hj : j ≤ l.length := (Nat.find_spec ex).1
  refine ⟨l.take j,l.drop j,(List.take_append_drop ..).symm,(Nat.find_spec ex).2,?_⟩
  intro i hi h
  have hij : i < j := by simpa [List.length_take,Nat.min_eq_left hj] using hi
  exact Nat.find_min ex hij ⟨by omega,by simpa [List.take_take,Nat.min_eq_left hij.le] using h⟩

theorem prefix_glue (a b : V) (A B C : Finset V → Prop)
    (hsub : ∀ X, C X → A X)
    (hglue : ∀ X Y, Disjoint X Y → A X → B Y → C (X ∪ Y)) :
    (cuts a b A).card + (cuts a b B).card ≤ (first a).card + (cuts a b C).card := by
  classical
  let D := cuts a b A \ cuts a b C
  let E := first a \ cuts a b B
  let P (r : List V) := A r.toFinset ∧ ¬ C r.toFinset
  let R (π ρ : Ranking V) := ∃ r x y : List V, Auxiliary.FirstPrefix P r ∧
    word π = a :: ((r ++ x) ++ b :: y) ∧ word ρ = a :: (x ++ b :: (r ++ y))
  have exists_out (π : ↥D) : ∃ ρ : ↥E, R π ρ := by
    obtain ⟨ha,hc⟩ := Finset.mem_sdiff.mp π.property
    obtain ⟨hfirst,l,y,hword,hAl⟩ := Finset.mem_filter.mp ha
    have hc' : ¬ C l.toFinset := fun h => hc (Finset.mem_filter.mpr ⟨hfirst,l,y,hword,h⟩)
    obtain ⟨r,x,hl,hr⟩ := min_prefix (P := P) (show P l from ⟨hAl,hc'⟩)
    subst l
    let out := a :: (x ++ b :: (r ++ y))
    have perm : out.Perm (word π) := by
      rw [hword]
      apply List.Perm.cons
      have hperm := (List.perm_append_comm (l₁ := x ++ [b]) (l₂ := r)).append_right y
      simpa [List.append_assoc] using hperm
    obtain ⟨ρ,hρ⟩ := word_exists out (perm.nodup_iff.mpr (word_nodup π.val))
      (fun v => perm.mem_iff.mpr (word_full π.val v))
    have h₁ : ρ ∈ first a := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [← word_idx,hρ]
      simp [out]
    have hB : ¬ B x.toFinset := by
      intro hBx
      have hn := word_nodup π.val
      rw [hword] at hn
      have nd := (List.nodup_cons.mp hn).2.of_append_left
      have ds : Disjoint r.toFinset x.toFinset := Finset.disjoint_left.mpr fun v hv hx =>
        List.disjoint_left.mp nd.disjoint (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hx)
      exact hc' (by simpa using hglue _ _ ds hr.1.1 hBx)
    refine ⟨⟨ρ,Finset.mem_sdiff.mpr ⟨h₁,?_⟩⟩,r,x,y,hr,hword,hρ⟩
    intro he
    obtain ⟨_,l',y',h',hl'⟩ := Finset.mem_filter.mp he
    exact hB ((split_unique h' hρ).1 ▸ hl')
  choose f hf using exists_out
  have inj : Function.Injective f := by
    intro π π' hh
    obtain ⟨r,x,y,hr,hi,ho⟩ := hf π
    obtain ⟨r',x',y',hr',hi',ho'⟩ := hf π'
    rw [← hh] at ho'
    obtain ⟨rfl,hs⟩ := split_unique ho ho'
    obtain ⟨rfl,rfl⟩ := Auxiliary.firstPrefix_unique hr hr' hs
    exact Subtype.ext (word_inj (hi.trans hi'.symm))
  have le : D.card ≤ E.card := Finset.card_le_card_of_injective inj
  have sc : cuts a b C ⊆ cuts a b A := by
    intro π hπ
    obtain ⟨h,l,r,e,hC⟩ := Finset.mem_filter.mp hπ
    exact Finset.mem_filter.mpr ⟨h,l,r,e,hsub _ hC⟩
  have sb : cuts a b B ⊆ first a := Finset.filter_subset _ _
  have hc := Finset.card_sdiff_add_card_eq_card sc
  have hb := Finset.card_sdiff_add_card_eq_card sb
  dsimp only [D,E] at le
  omega

theorem fiber_eq_cuts {U : Type*} (T : Digraph U) (G : Digraph V) (x y : U) {a b : V}
    (hab : a ≠ b) :
    fiber T G x y a b =
      (cuts a b fun X => supports T G x y a b (insert a (insert b (X : Set V)))).card := by
  apply congrArg Finset.card
  ext π
  simp only [cuts,Finset.mem_filter,and_congr_right_iff]
  intro hπ
  obtain ⟨l,r,h⟩ := split_word hab hπ
  constructor
  · rw [through_split h]
    exact fun hA => ⟨l,r,h,hA⟩
  · rintro ⟨l',r',h',hA⟩
    rwa [through_split h']

end ErdosSosDigraphs.States
