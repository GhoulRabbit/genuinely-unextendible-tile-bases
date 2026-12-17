import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A coordinate line through x uses the symbols preserving its value.
    Slices free precisely the coordinates in s. -/
open Finset
namespace ProductTile
variable {X Q R : Type} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
  [DecidableEq R] [Zero R]

def live (A : (X → Q) → R) : Finset (X → Q) := univ.filter fun x => A x ≠ 0
def level (A : (X → Q) → R) (x : X → Q) (i : X) : Finset Q :=
  univ.filter fun v => A (Function.update x i v) = A x
def slice (A : (X → Q) → R) (x : X → Q) (s : Finset X) : Finset (X → Q) :=
  univ.filter fun y => A y = A x ∧ ∀ i, i ∉ s → y i = x i

variable {A : (X → Q) → R} {x : X → Q}

omit [DecidableEq Q] in
@[simp] theorem mem_live : x ∈ live A ↔ A x ≠ 0 := by simp [live]

omit [Fintype X] [DecidableEq Q] [Zero R] in
@[simp] theorem mem_level {i : X} {v : Q} :
    v ∈ level A x i ↔ A (Function.update x i v) = A x := by simp [level]

omit [Zero R] in
@[simp] theorem mem_slice {s : Finset X} {y : X → Q} :
    y ∈ slice A x s ↔ A y = A x ∧ ∀ i, i ∉ s → y i = x i := by simp [slice]

omit [Zero R] in
theorem level_bound {i : X} :
    (level A x i).card ≤ (slice A x {i}).card := by
  apply card_le_card_of_injOn (fun v => Function.update x i v)
  · intro v hv
    refine mem_slice.mpr ⟨mem_level.mp hv, ?_⟩
    intro j hj
    exact Function.update_of_ne (by simpa using hj) _ _
  · intro v _ w _ h
    simpa using congrFun h i

theorem count_slice {h : ℕ} (hx : A x ≠ 0)
    (hm : ∀ y, A y ≠ 0 → ∀ i, h ≤ (level A y i).card) (s : Finset X) :
    h ^ s.card ≤ (slice A x s).card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero]
    exact one_le_card.mpr ⟨x, mem_slice.mpr ⟨rfl, fun _ _ => rfl⟩⟩
  | @insert i s hi ih =>
    let f := fun y : X → Q => slice A y {i}
    have hd : (↑(slice A x s) : Set (X → Q)).PairwiseDisjoint f := by
      intro u hu v hv hne
      apply Finset.disjoint_left.mpr
      intro w hwu hwv
      apply hne
      funext j
      by_cases hj : j = i
      · subst j
        exact ((mem_slice.mp hu).2 _ hi).trans ((mem_slice.mp hv).2 _ hi).symm
      · have hn : j ∉ ({i} : Finset X) := by simpa using hj
        exact ((mem_slice.mp hwu).2 _ hn).symm.trans ((mem_slice.mp hwv).2 _ hn)
    have hs : (slice A x s).biUnion f ⊆ slice A x (insert i s) := by
      intro w hw
      obtain ⟨v, hv, hwv⟩ := mem_biUnion.mp hw
      refine mem_slice.mpr ⟨(mem_slice.mp hwv).1.trans (mem_slice.mp hv).1, ?_⟩
      intro j hj
      have ht := not_or.mp (mt (Finset.mem_insert.mpr) hj)
      exact ((mem_slice.mp hwv).2 j (by simpa using ht.1)).trans ((mem_slice.mp hv).2 j ht.2)
    rw [card_insert_of_not_mem hi, pow_succ]
    refine (Nat.mul_le_mul_right h ih).trans ?_
    apply le_trans _ (card_le_card hs)
    rw [card_biUnion hd]
    have sumh : (slice A x s).card * h = ∑ _y ∈ slice A x s, h := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    rw [sumh]
    apply Finset.sum_le_sum
    intro y hy
    have hy' : A y ≠ 0 := by rw [(mem_slice.mp hy).1]; exact hx
    exact (hm y hy' i).trans level_bound

def Smallest (A : (X → Q) → R) (x : X → Q) (i : X) : Prop :=
  A x ≠ 0 ∧ ∀ y, A y ≠ 0 → ∀ k, (level A x i).card ≤ (level A y k).card

omit [DecidableEq Q] in
theorem exists_smallest [Nonempty X] (hA : ∃ x, A x ≠ 0) : ∃ x i, Smallest A x i := by
  obtain ⟨u, hu⟩ := hA
  obtain ⟨k⟩ := (inferInstance : Nonempty X)
  let d : Finset ((X → Q) × X) := univ.filter fun v => A v.1 ≠ 0
  have hd : d.Nonempty := ⟨(u,k), mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨⟨x,i⟩,hm,hl⟩ := exists_min_image d (fun v => (level A v.1 v.2).card) hd
  exact ⟨x, i, (mem_filter.mp hm).2, fun y hy j => hl (y,j) (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

theorem slice_sub_live (hx : A x ≠ 0) (s : Finset X) : slice A x s ⊆ live A := by
  intro z hz
  rw [mem_live, (mem_slice.mp hz).1]
  exact hx

theorem min_bound {i : X} (hm : Smallest A x i) :
    (level A x i).card ^ Fintype.card X ≤ (live A).card := by
  exact (count_slice hm.1 hm.2 univ).trans (card_le_card (slice_sub_live hm.1 _))

theorem rigid {i : X} (hm : Smallest A x i)
    (hu : (live A).card ≤ (level A x i).card ^ Fintype.card X) :
    ∀ y, A y ≠ 0 → A y = A x := by
  have eqn := eq_of_subset_of_card_le (slice_sub_live hm.1 univ)
    (hu.trans (count_slice hm.1 hm.2 univ))
  intro y hy
  have h : y ∈ live A := mem_live.mpr hy
  rw [← eqn] at h
  exact (mem_slice.mp h).1
end ProductTile
