module

public import ErdosSosDigraphs.Leaf
public import ErdosSosDigraphs.Sharp

@[expose] public section
namespace ErdosSosDigraphs.States

open Digraph Prefix
variable {U V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

theorem fiber_zero {T : Digraph U} {G : Digraph V} {x y : U} {a b : V}
    (h : ¬fits T G x y a b) : fiber T G x y a b = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_false_of_mem
  rintro π _ ⟨φ,hφ,rfl,rfl,_⟩
  exact h ⟨hφ x y,hφ y x⟩

theorem fit_sum (T : Digraph U) (hT : T.IsOriented) (G : Digraph V) [DecidableRel G.Arc]
    (hG : G.IsEulerian) (x y : U) (hxy : T.underlyingGraph.Adj x y) :
    (∑ a : V, ∑ b : V, if fits T G x y a b then (first a).card else 0) =
      G.arcCount * (Fintype.card V - 1).factorial := by
  classical
  rw [G.arcCount_eq_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,first_card]
  rw [fit_neighbors T hT G hG hxy a]

private theorem flip_le (T : Digraph U) (G : Digraph V) (x y : U) (a b : V) :
    fiber T G x y a b ≤ fiber T G y x b a := by
  classical
  apply Finset.card_le_card_of_injOn (fun π => (Equiv.swap a b).trans π)
  · intro π h
    obtain ⟨h₀,φ,hφ,hx,hy,hm⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨by simpa [first] using h₀,φ,hφ,hy,hx,?_⟩
    intro z
    change π (Equiv.swap a b (φ z)) ≤ π (Equiv.swap a b a)
    rw [Equiv.swap_apply_left]
    by_cases hz : φ z = a
    · simp [hz]
    by_cases hz' : φ z = b
    · rw [hz',Equiv.swap_apply_right]
      have hv := (Finset.mem_filter.mp h₀).2
      exact Fin.le_def.mpr (by omega)
    · rw [Equiv.swap_apply_of_ne_of_ne hz hz']
      exact hm z
  · intro π _ ρ _ he
    exact Equiv.ext fun u => by simpa using DFunLike.congr_fun he (Equiv.swap a b u)

theorem flip (T : Digraph U) (G : Digraph V) {x y : U} (hxy : x ≠ y) :
    G.goodStateCount T x y = G.goodStateCount T y x := by
  rw [count_eq_sum _ _ hxy,count_eq_sum _ _ hxy.symm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact le_antisymm (flip_le ..) (flip_le ..)

theorem base_count [Fintype U] (T : Digraph U) (hT : T.IsOrientedTree)
    (hcard : Fintype.card U = 2) (G : Digraph V) [DecidableRel G.Arc] (hG : G.IsEulerian)
    (x y : U) (hxy : T.underlyingGraph.Adj x y) :
    G.goodStateCount T x y = G.arcCount * (Fintype.card V - 1).factorial := by
  classical
  rw [count_eq_sum _ _ hxy.ne, ← fit_sum T hT.1 G hG x y hxy]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : fits T G x y a b
  · rw [ite_eq_left h]
    have hab : a ≠ b := by rintro rfl; exact G.loopless _ (hxy.elim h.1 h.2)
    have hc : Fintype.card ({x}ᶜ : Set U) ≤ 1 := by
      rw [Fintype.card_compl_set,hcard]
      simp
    have := Fintype.card_le_one_iff_subsingleton.mp hc
    have all (w : U) : w = x ∨ w = y := by
      by_cases h : w = x
      · exact Or.inl h
      · exact Or.inr (congrArg Subtype.val (Subsingleton.elim
          (⟨w,h⟩ : ({x}ᶜ : Set U)) ⟨y,hxy.ne.symm⟩))
    let f : U → V := fun w => if w = x then a else b
    have ex : f x = a := by simp [f]
    have ey : f y = b := by simp [f,hxy.ne.symm]
    have inj : Function.Injective f := by
      intro i j h
      rcases all i with rfl | rfl <;> rcases all j with rfl | rfl <;> simp_all
    apply congrArg Finset.card
    apply Finset.filter_true_of_mem
    intro π hπ
    refine ⟨⟨f,inj⟩,?_,ex,ey,?_⟩
    · intro i j
      rcases all i with rfl | rfl <;> rcases all j with rfl | rfl <;>
        change T.Arc _ _ → G.Arc (f _) (f _) <;> simp only [ex,ey] <;>
        first | exact h.1 | exact h.2 | exact fun he => (T.loopless _ he).elim
    · intro w
      rcases all w with he | he <;> subst w
      · change (π (f x)).val ≤ (π b).val
        rw [ex,(Finset.mem_filter.mp hπ).2]
        omega
      · change π (f y) ≤ π b
        rw [ey]
  · rw [ite_eq_right h, fiber_zero h]

end ErdosSosDigraphs.States
