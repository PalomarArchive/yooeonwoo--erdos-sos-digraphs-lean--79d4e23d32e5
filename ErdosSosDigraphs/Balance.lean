module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

@[expose] public section

namespace ErdosSosDigraphs

namespace Prefix

variable {V : Type*} [DecidableEq V] {n : ℕ}
abbrev Order (V : Type*) (n : ℕ) := V ≃ Fin n

def before (π : Order V n) (a : V) : Set V := {z | π z < π a}
def through (π : Order V n) (a : V) : Set V := {z | π z ≤ π a}

/-- Exchanging the two marked labels takes the open prefix at the old mark
into the closed prefix at the new one. -/
theorem before_subset_swap (π : Order V n) (a b : V) :
    before π a ⊆ through ((Equiv.swap a b).trans π) b := by
  intro z hz
  change π z < π a at hz
  change π (Equiv.swap a b z) ≤ π (Equiv.swap a b b)
  rw [Equiv.swap_apply_right]
  by_cases h : z = b
  · subst z
    simp
  · rw [Equiv.swap_apply_of_ne_of_ne (fun hz' => (ne_of_lt hz) (congrArg π hz')) h]
    exact hz.le

attribute [local instance] Classical.propDecidable

/-- Finite form of the balanced-prefix inequality. The collection of
orders may be restricted, provided it is invariant under the indicated swaps. -/
theorem balanced (D I J : Finset V) (W : Finset (Order V n))
    (hI : I ⊆ D) (hJ : J ⊆ D) (hIJ : I.card = J.card)
    (hswap : ∀ a ∈ D, ∀ b ∈ D, ∀ π ∈ W, (Equiv.swap a b).trans π ∈ W)
    (F : Set V → Prop) (hF : Monotone F) :
    (∑ a ∈ I, (W.filter (fun π => F (through π a))).card) ≤
      (∑ b ∈ J, (W.filter (fun π => F (before π b))).card) + W.card := by
  classical
  let P (a : V) := (W.filter (fun π => F (through π a))).card
  let M (a : V) := (W.filter (fun π => F (before π a))).card
  have cross (a : V) (ha : a ∈ D) (b : V) (hb : b ∈ D) : M a ≤ P b := by
    apply Finset.card_le_card_of_injOn (fun π => (Equiv.swap a b).trans π)
    · intro π hπ
      obtain ⟨hW, h⟩ := Finset.mem_filter.mp hπ
      exact Finset.mem_filter.mpr ⟨hswap a ha b hb π hW, hF (before_subset_swap π a b) h⟩
    · intro π _ ρ _ he
      apply Equiv.ext
      intro z
      have he' := DFunLike.congr_fun he (Equiv.swap a b z)
      simpa using he'
  have one (π : Order V n) :
      (D.filter (fun a => F (through π a))).card ≤
        (D.filter (fun a => F (before π a))).card + 1 := by
    let A := D.filter (fun a => F (through π a))
    let B := D.filter (fun a => F (before π a))
    have hsub : B ⊆ A := fun a ha => by
      obtain ⟨ha,h⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha,hF (a := before π a) (b := through π a) (fun z hz => (show π z < π a from hz).le) h⟩
    have hdiff : (A \ B).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ha' := Finset.mem_sdiff.mp ha
      have hb' := Finset.mem_sdiff.mp hb
      have qa := Finset.mem_filter.mp ha'.1
      have qb := Finset.mem_filter.mp hb'.1
      rcases lt_trichotomy (π a) (π b) with h | h | h
      · exact (hb'.2 (Finset.mem_filter.mpr ⟨qb.1,hF (a := through π a) (b := before π b) (fun z hz => lt_of_le_of_lt (show π z ≤ _ from hz) h) qa.2⟩)).elim
      · exact π.injective h
      · exact (ha'.2 (Finset.mem_filter.mpr ⟨qa.1,hF (a := through π b) (b := before π a) (fun z hz => lt_of_le_of_lt (show π z ≤ _ from hz) h) qb.2⟩)).elim
    have he := Finset.card_sdiff_add_card_eq_card hsub
    change A.card ≤ B.card + 1
    omega
  have all : ∑ a ∈ D, P a ≤ (∑ a ∈ D, M a) + W.card := by
    have h := Finset.sum_le_sum (s := W) (fun π _ => one π)
    simpa only [P,M,Finset.card_filter,Finset.sum_add_distrib,Finset.sum_const,
      Nat.smul_one_eq_cast,Nat.cast_id,Finset.sum_comm (s := W) (t := D)] using h
  have ce : (D \ J).card = (D \ I).card := by simp [Finset.card_sdiff_of_subset,hI,hJ,hIJ]
  let e := Fintype.equivOfCardEq (α := ↥(D \ J)) (β := ↥(D \ I)) (by simpa using ce)
  have rest : (∑ a ∈ D \ J, M a) ≤ ∑ b ∈ D \ I, P b := by
    rw [← Finset.sum_coe_sort (D \ J), ← Finset.sum_coe_sort (D \ I)]
    calc
      _ ≤ ∑ a : ↥(D \ J), P (e a) := Finset.sum_le_sum fun a _ =>
        cross a (Finset.mem_sdiff.mp a.property).1 _ (Finset.mem_sdiff.mp (e a).property).1
      _ = _ := e.sum_comp fun b => P b
  have hi := Finset.sum_sdiff hI (f := P)
  have hj := Finset.sum_sdiff hJ (f := M)
  change ∑ a ∈ I, P a ≤ (∑ a ∈ J, M a) + W.card
  omega

end Prefix
end ErdosSosDigraphs
