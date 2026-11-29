module

public import ErdosSosDigraphs.States
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace ErdosSosDigraphs.States
open Prefix

variable {V : Type*} [Fintype V] [DecidableEq V]

def word (π : Ranking V) : List V := List.ofFn π.symm

omit [DecidableEq V] in
theorem word_full (π : Ranking V) (v : V) : v ∈ word π := by
  exact List.mem_ofFn.mpr ⟨π v,π.symm_apply_apply v⟩

omit [DecidableEq V] in
theorem word_nodup (π : Ranking V) : (word π).Nodup :=
  List.nodup_ofFn_ofInjective π.symm.injective

theorem word_idx (π : Ranking V) (v : V) : (word π).idxOf v = (π v).val := by
  let i : Fin (word π).length := ⟨(π v).val,by simp [word]⟩
  have hi := (word_nodup π).idxOf_getElem i
  simpa [word,i] using hi

omit [DecidableEq V] in
theorem word_inj : Function.Injective (word (V := V)) := by
  intro π ρ h
  have e : π.symm = ρ.symm := Equiv.ext (congrFun (List.ofFn_injective h))
  exact congrArg Equiv.symm e

theorem word_exists (l : List V) (hd : l.Nodup) (hall : ∀ v, v ∈ l) :
    ∃ π : Ranking V, word π = l := by
  let e := List.Nodup.getEquivOfForallMemList l hd hall
  have hlen : l.length = Fintype.card V := by simpa using Fintype.card_congr e
  refine ⟨e.symm.trans (finCongr hlen), ?_⟩
  apply List.ext_getElem
  · simp [word,hlen]
  · intro i h₁ h₂
    simp [word,e]

theorem split_word {a b : V} (h : a ≠ b) {π : Ranking V} (hπ : π ∈ first a) :
    ∃ l r : List V, word π = a :: (l ++ b :: r) := by
  have hidx : (word π).idxOf a = 0 := (word_idx π a).trans (Finset.mem_filter.mp hπ).2
  obtain ⟨s,t,eq⟩ := List.append_of_mem (word_full π a)
  have hnot : a ∉ s := by
    have hn := word_nodup π
    rw [eq,List.nodup_append] at hn
    exact fun hm => hn.2.2 a hm a (by simp) rfl
  have hs : s = [] := by
    rw [eq,List.idxOf_append_of_notMem hnot] at hidx
    simpa using hidx
  subst s
  simp only [List.nil_append] at eq
  have hb := word_full π b
  rw [eq,List.mem_cons] at hb
  obtain ⟨l,r,hr⟩ := List.append_of_mem (hb.resolve_left h.symm)
  exact ⟨l,r,by rw [eq,hr]⟩

theorem through_split {π : Ranking V} {a b : V} {l r : List V}
    (h : word π = a :: (l ++ b :: r)) : through π b = insert a (insert b (l.toFinset : Set V)) := by
  classical
  have nd := word_nodup π
  rw [h,List.nodup_cons,List.nodup_append] at nd
  have hab : a ≠ b := fun he => nd.1 (by simp [he])
  have hb : b ∉ l := fun hm => nd.2.2.2 b hm b (by simp) rfl
  have hi : (π b).val = l.length + 1 := by
    rw [← word_idx, h, List.idxOf_cons_ne _ hab, List.idxOf_append_of_notMem hb]
    simp
  ext z
  change (π z).val ≤ (π b).val ↔ _
  rw [hi, ← word_idx]
  have eq := List.mem_take_iff_idxOf_lt (n := l.length + 2) (word_full π z)
  rw [← Nat.lt_succ_iff, ← eq, h]
  simp [List.take_append,List.take_of_length_le (show l.length ≤ l.length + 1 by omega),or_comm]

theorem split_unique {a b : V} {l r l' r' : List V} {π : Ranking V}
    (h : word π = a :: (l ++ b :: r)) (h' : word π = a :: (l' ++ b :: r')) :
    l = l' ∧ r = r' := by
  have nd := word_nodup π
  rw [h,List.nodup_cons,List.nodup_append] at nd
  have hm : b ∉ l := fun h => nd.2.2.2 b h b (by simp) rfl
  have nd' := word_nodup π
  rw [h',List.nodup_cons,List.nodup_append] at nd'
  have hm' : b ∉ l' := fun h => nd'.2.2.2 b h b (by simp) rfl
  have e := List.cons.inj (h.symm.trans h') |>.2
  have len := congrArg (List.idxOf b) e
  simp [List.idxOf_append_of_notMem hm,List.idxOf_append_of_notMem hm'] at len
  have leq := congrArg (List.take l.length) e
  simp [len] at leq
  subst l'
  exact ⟨rfl,List.cons.inj (List.append_cancel_left e) |>.2⟩

end ErdosSosDigraphs.States
