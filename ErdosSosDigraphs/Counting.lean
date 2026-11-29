module

public import ErdosSosDigraphs.States
public import ErdosSosDigraphs.Trees

@[expose] public section

namespace ErdosSosDigraphs
namespace States

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

private def wins (φ : U ↪ V) (x y : U) : Finset (Ranking V) := by
  classical
  exact (first (φ x)).filter fun π => ∀ z, π (φ z) ≤ π (φ y)

private theorem wins_le (φ : U ↪ V) (x y z : U) (hy : x ≠ y) (hz : x ≠ z) :
    (wins φ x y).card ≤ (wins φ x z).card := by
  classical
  let s := Equiv.swap (φ y) (φ z)
  have hs (u : U) : s (φ u) = φ (Equiv.swap y z u) := by
    by_cases h : u = y
    · subst u; simp [s]
    by_cases h' : u = z
    · subst u; simp [s]
    simp [s, Equiv.swap_apply_of_ne_of_ne h h',Equiv.swap_apply_of_ne_of_ne
      (φ.injective.ne h) (φ.injective.ne h')]
  apply Finset.card_le_card_of_injOn (fun π => s.trans π)
  · intro π hπ
    obtain ⟨hπ,hm⟩ := Finset.mem_filter.mp hπ
    apply Finset.mem_filter.mpr
    constructor
    · simpa [first,hs,Equiv.swap_apply_of_ne_of_ne hy hz] using hπ
    · intro u
      change π (s (φ u)) ≤ π (s (φ z))
      simpa [hs] using hm (Equiv.swap y z u)
  · intro π _ ρ _ he
    apply Equiv.ext
    intro a
    simpa [s] using DFunLike.congr_fun he (s a)

private theorem wins_bound (φ : U ↪ V) (x y : U) (hy : x ≠ y) :
    (Fintype.card U - 1) * (wins φ x y).card ≤ (Fintype.card V - 1).factorial := by
  classical
  let D := Finset.univ.erase x
  have h (z : U) (hz : z ∈ D) : (wins φ x y).card ≤ (wins φ x z).card :=
    wins_le φ x y z hy (Finset.ne_of_mem_erase hz).symm
  have hπ (π : Ranking V) :
      (D.filter (fun z => ∀ u, π (φ u) ≤ π (φ z))).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact φ.injective (π.injective (le_antisymm ((Finset.mem_filter.mp hb).2 a)
      ((Finset.mem_filter.mp ha).2 b)))
  have bound := Finset.sum_le_sum (s := first (φ x)) (fun π _ => hπ π)
  simp only [Finset.card_filter] at bound
  rw [Finset.sum_comm] at bound
  have tot := Finset.sum_le_sum h
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.mul_one,Nat.cast_id,first_card] at bound
  simp [D] at tot
  change _ ≤ (Fintype.card V - 1).factorial
  apply le_trans _ bound
  simpa only [wins, Finset.card_filter, D, Finset.sum_const, Finset.card_erase_of_mem,
    Finset.mem_univ, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] using Finset.sum_le_sum h

/-- A witnessing embedding and its ranking determine the marked state uniquely. -/
theorem count_witnesses (T : Digraph U) (G : Digraph V) (x y : U) (hy : x ≠ y) :
    (Fintype.card U - 1) * G.goodStateCount T x y ≤
      T.embCount G * (Fintype.card V - 1).factorial := by
  classical
  let E := {φ : U ↪ V // T.IsEmbedding G φ}
  let S := {p : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V) //
    1 ≤ p.2.val ∧ ∃ φ : U ↪ V, T.IsEmbedding G φ ∧ (p.1.symm (φ x)).val = 0 ∧
      φ y = p.1 p.2 ∧ ∀ z, p.1.symm (φ z) ≤ p.2}
  let φ (s : S) := s.property.2.choose
  have hs (s : S) := s.property.2.choose_spec
  let f (s : S) : Σ e : E, ↥(wins e.val x y) :=
    ⟨⟨φ s,(hs s).1⟩, s.val.1.symm, by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hs s).2.1⟩,?_⟩
      intro u
      have he : φ s y = s.val.1 s.val.2 := (hs s).2.2.1
      dsimp
      change s.val.1.symm (φ s u) ≤ s.val.1.symm (φ s y)
      rw [he,Equiv.symm_apply_apply]
      exact (hs s).2.2.2 u⟩
  have inj : Function.Injective f := by
    intro a b eq
    have eφ : φ a = φ b := congrArg (fun q => q.1.val) eq
    have eπ : a.val.1.symm = b.val.1.symm := congrArg (fun q => q.2.val) eq
    have he : a.val.1 = b.val.1 := congrArg Equiv.symm eπ
    apply Subtype.ext
    apply Prod.ext he
    apply b.val.1.injective
    exact (DFunLike.congr_fun he.symm a.val.2).trans (((hs a).2.2.1).symm.trans
      ((DFunLike.congr_fun eφ y).trans (hs b).2.2.1))
  have hcard := Fintype.card_le_of_injective f inj
  have hbound := Finset.sum_le_sum (s := (Finset.univ : Finset E))
    (fun e _ => wins_bound e.val x y hy)
  rw [← Finset.mul_sum] at hbound
  simp only [Fintype.card_sigma, Fintype.card_coe] at hcard
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hbound
  simpa only [Digraph.goodStateCount,Digraph.embCount,Nat.card_eq_fintype_card,S,E] using
    (Nat.mul_le_mul_left (Fintype.card U - 1) hcard).trans hbound

end States
end ErdosSosDigraphs
