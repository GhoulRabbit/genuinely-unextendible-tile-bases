import Tile.Fibres
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Recovery is stated at a fixed base and a fixed cut. Each opposite coordinate
indexes one of the chosen recovery addresses. The equivalence permutes one
input symbol when everything else is fixed. -/
open Finset
namespace ProductTile
variable {X Y Q R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Q] [DecidableEq Q] [DecidableEq R] [CommSemiring R] [IsCancelMulZero R]

def Reads (A : (X → Q) → R) (B : (Y → Q) → R) : Prop :=
  ∀ (x : X → Q) (i : X), ∃ (e : Y → (Y → Q) → Equiv.Perm Q) (D : Y → Q → R),
    Function.Injective (fun y => fun k => (e k y) (x i)) ∧
    ∀ (k : Y) (y : Y → Q) (v : Q),
      A (Function.update x i v) * B y = D k (e k y v) * B y

variable {A : (X → Q) → R} {B : (Y → Q) → R}

omit [Fintype X] [DecidableEq Q] in
theorem upper (hr : Reads A B) {b : Y → Q} (hb : B b ≠ 0)
    (x : X → Q) (i : X) :
    (live B).card ≤ (level A x i).card ^ Fintype.card Y := by
  obtain ⟨e,D,hj,h⟩ := hr x i
  let f := fun y : Y → Q => fun k => (e k b).symm (e k y (x i))
  have map : ∀ y ∈ live B, f y ∈ Fintype.piFinset (fun _ : Y => level A x i) := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro k
    rw [mem_level]
    have hy' : B y ≠ 0 := mem_live.mp hy
    have ht : A (Function.update x i (x i)) = D k (e k y (x i)) := mul_right_cancel₀ hy' (h k y (x i))
    rw [Function.update_eq_self] at ht
    have ht' := mul_right_cancel₀ hb (h k b (f y k))
    simp only [f, Equiv.apply_symm_apply] at ht'
    exact ht'.trans ht.symm
  have hinj : Function.Injective f := by
    intro y z he
    apply hj
    funext k
    exact (e k b).symm.injective (congrFun he k)
  have hh := card_le_card_of_injOn f map (hinj.injOn)
  rwa [Fintype.card_piFinset, prod_const, card_univ] at hh

omit [Fintype Y] in
theorem compare_lines [Nonempty X] {x : X → Q} {i : X} (y : Y → Q) (j : Y)
    (ha : Smallest A x i) (hba : Reads B A) :
    (level A x i).card ≤ (level B y j).card := by
  apply (Nat.pow_le_pow_iff_left (Fintype.card_pos (α := X)).ne').mp
  exact (min_bound ha).trans (upper hba ha.1 y j)

theorem flat [Nonempty X] [Nonempty Y]
    (hna : ∃ x, A x ≠ 0) (hnb : ∃ y, B y ≠ 0) (hab : Reads A B) (hba : Reads B A) :
    ∃ x, A x ≠ 0 ∧ ∀ u, A u ≠ 0 → A u = A x := by
  obtain ⟨x,i,ha⟩ := exists_smallest hna
  obtain ⟨y,j,hb⟩ := exists_smallest hnb
  have he := le_antisymm (compare_lines y j ha hba) (compare_lines x i hb hab)
  refine ⟨x,ha.1,rigid ha ?_⟩
  rw [he]
  exact upper hba ha.1 y j

omit [DecidableEq Q] [IsCancelMulZero R] in
theorem total_nonzero [CharZero R] [NoZeroDivisors R] {x : X → Q} (hx : A x ≠ 0)
    (hflat : ∀ y, A y ≠ 0 → A y = A x) : (∑ y, A y) ≠ 0 := by
  have ht : ∑ y, A y = ∑ y ∈ live A, A x := by
    rw [live, sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases hy : A y ≠ 0
    · rw [ite_eq_left hy]
      exact hflat y hy
    · rw [ite_eq_right hy]
      exact not_not.mp hy
  have hn : 0 < (live A).card := card_pos.mpr ⟨x,mem_live.mpr hx⟩
  rw [ht, sum_const, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hx

theorem misses_stopper [Nonempty X] [Nonempty Y] [CharZero R] [NoZeroDivisors R]
    (hna : ∃ x, A x ≠ 0) (hnb : ∃ y, B y ≠ 0) (hab : Reads A B) (hba : Reads B A) :
    (∑ x, ∑ y, A x * B y) ≠ 0 := by
  obtain ⟨x,hx,ha⟩ := flat hna hnb hab hba
  obtain ⟨y,hy,hb⟩ := flat hnb hna hba hab
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_ne_zero (total_nonzero hx ha) (total_nonzero hy hb)
end ProductTile
