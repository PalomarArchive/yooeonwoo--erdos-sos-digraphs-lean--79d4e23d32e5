module

public import ErdosSosDigraphs.Defs
public import ErdosSosDigraphs.Balance

@[expose] public section

namespace ErdosSosDigraphs
namespace States

open Prefix

variable {U V : Type*} [Fintype V] [DecidableEq V]
abbrev Ranking (V : Type*) [Fintype V] := Order V (Fintype.card V)

def supports (T : Digraph U) (G : Digraph V) (x y : U) (a b : V) (A : Set V) : Prop :=
  ∃ φ : U ↪ V, T.IsEmbedding G φ ∧ φ x = a ∧ φ y = b ∧ ∀ z, φ z ∈ A

def first (a : V) : Finset (Ranking V) := Finset.univ.filter (fun π => (π a).val = 0)

attribute [local instance] Classical.propDecidable

noncomputable def fiber (T : Digraph U) (G : Digraph V) (x y : U) (a b : V) :=
  ((first a).filter (fun π => supports T G x y a b (through π b))).card

theorem first_const (a b : V) : (first a).card = (first b).card := by
  classical
  apply Finset.card_bij' (fun π _ => (Equiv.swap a b).trans π)
    (fun π _ => (Equiv.swap a b).trans π) <;> simp [first] <;> intro π _ <;> apply Equiv.ext <;> simp

theorem sum_first (hn : 0 < Fintype.card V) :
    ∑ a : V, (first a).card = (Fintype.card V).factorial := by
  classical
  let z : Fin (Fintype.card V) := ⟨0, hn⟩
  have one (π : Ranking V) : ∑ a : V, (if (π a).val = 0 then 1 else 0 : ℕ) = 1 := by
    rw [← Finset.card_filter]
    have e : (Finset.univ.filter (fun a => (π a).val = 0)) = {π.symm z} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [← π.apply_eq_iff_eq, π.apply_symm_apply]
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    rw [e,Finset.card_singleton]
  simp only [first, Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.mul_one,Nat.cast_id]
  exact Fintype.card_equiv (Fintype.equivFin V)

theorem first_card (a : V) : (first a).card = (Fintype.card V - 1).factorial := by
  have h := sum_first (V := V) (Fintype.card_pos_iff.mpr ⟨a⟩)
  simp_rw [fun b => first_const b a] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  have hf := Nat.factorial_succ (Fintype.card V - 1)
  rw [Nat.sub_add_cancel hn] at hf
  exact Nat.eq_of_mul_eq_mul_left hn (h.trans hf)

private def stateReindex : ((Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) ≃
    (Ranking V × V) where
  toFun p := (p.1.symm, p.1 p.2)
  invFun q := (q.1.symm, q.1 q.2)
  left_inv p := by simp
  right_inv q := by simp

theorem count_eq_sum (T : Digraph U) (G : Digraph V) {x y : U} (hxy : x ≠ y) :
    G.goodStateCount T x y = ∑ a : V, ∑ b : V, fiber T G x y a b := by
  classical
  let Q (π : Ranking V) (a b : V) := (π a).val = 0 ∧ supports T G x y a b (through π b)
  have sub (π : Ranking V) (b : V) :
      (Finset.univ.filter (fun a => Q π a b)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha a' ha'
    exact π.injective (Fin.ext (((Finset.mem_filter.mp ha).2.1).trans
      ((Finset.mem_filter.mp ha').2.1).symm))
  have ind (π : Ranking V) (b : V) : (if ∃ a, Q π a b then 1 else 0) =
      ∑ a : V, (if Q π a b then 1 else 0 : ℕ) := by
    rw [← Finset.card_filter]
    split_ifs with h
    · obtain ⟨a,ha⟩ := h
      have hp : 0 < (Finset.univ.filter (fun a => Q π a b)).card := Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
      have := sub π b
      omega
    · symm
      exact Finset.card_eq_zero.mpr (Finset.filter_false_of_mem (fun a _ ha => h ⟨a,ha⟩))
  have e (p : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) :
      (1 ≤ p.2.val ∧ ∃ φ : U ↪ V, T.IsEmbedding G φ ∧ (p.1.symm (φ x)).val = 0 ∧
        φ y = p.1 p.2 ∧ ∀ z, p.1.symm (φ z) ≤ p.2) ↔
        ∃ a, Q p.1.symm a (p.1 p.2) := by
    constructor
    · rintro ⟨_,φ,hφ,hx,hy,hz⟩
      exact ⟨φ x,hx,φ,hφ,rfl,hy,fun z => by simpa [through] using hz z⟩
    · rintro ⟨a,ha,φ,hφ,hx,hy,hz⟩
      have ne : p.1.symm (φ x) ≠ p.2 := by
        intro he
        exact hxy (φ.injective ((p.1.symm_apply_eq.mp he).trans hy.symm))
      have hx' : (p.1.symm (φ x)).val = 0 := hx ▸ ha
      have hj : 1 ≤ p.2.val := by
        by_contra! hj
        exact ne (Fin.ext (by omega))
      exact ⟨hj,φ,hφ,hx',hy,fun z => by simpa [through] using hz z⟩
  unfold Digraph.goodStateCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp_rw [e]
  let f (q : Ranking V × V) : ℕ := if ∃ a, Q q.1 a q.2 then 1 else 0
  change ∑ p, f (stateReindex p) = _
  rw [Equiv.sum_comp stateReindex f, Fintype.sum_prod_type]
  simp only [f, ind]
  simp only [fiber,first,Finset.filter_filter, Finset.card_filter,Q]
  conv_lhs => enter [2,π]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

end States
end ErdosSosDigraphs
