import Tile.Choose

/-! An array indexed by two address words and two words of symbols. The linear
coordinates on the right are reversed to reuse the one-sided argument. -/
open Module Submodule
namespace ProductTile
variable {K X Y J L R : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype X]
  [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq R] [CommSemiring R]
  [IsCancelMulZero R]

structure Chart (K X Y J : Type) [Field K] where
  row : X → J → Dual K ((X → K) × (Y → K))
  base : X → J
  standard : ∀ i x y, row i (base i) (x,y) = x i
  oneSide : ∀ (a : X → J) (y : Y → K), Function.Injective
    (fun (x : X → K) => fun i => row i (a i) (x,y))
  spanning : ∀ i, span K (Set.range (row i)) = ⊤

def symbols (c : Chart K X Y J) (a : X → J) (x : X → K) (y : Y → K) : X → K :=
  fun i => c.row i (a i) (x,y)

omit [Fintype K] [DecidableEq K] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
@[simp] theorem standard_word (c : Chart K X Y J) (x : X → K) (y : Y → K) :
    symbols c c.base x y = x := by
  funext i
  exact c.standard i x y

omit [Fintype K] [DecidableEq K] [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem changed_word (c : Chart K X Y J) (x : X → K) (y : Y → K) (i : X) (j : J) (v : K) :
    symbols c (Function.update c.base i j) (Function.update x i v) y =
      Function.update x i (c.row i j (Function.update x i v,y)) := by
  funext k
  by_cases h : k = i
  · subst k
    simp only [symbols, Function.update_self]
  · simp only [symbols, Function.update_of_ne h, c.standard]

omit [Fintype K] [DecidableEq K] [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem changed_inj (c : Chart K X Y J) (x : X → K) (y : Y → K) (i : X) (j : J) :
    Function.Injective (fun v => c.row i j (Function.update x i v,y)) := by
  intro v w he
  have hu : symbols c (Function.update c.base i j) (Function.update x i v) y =
      symbols c (Function.update c.base i j) (Function.update x i w) y := by
    rw [changed_word, changed_word]
    exact congrArg (Function.update x i) he
  simpa using congrFun (c.oneSide _ _ hu) i

omit [DecidableEq K] [Fintype X] [DecidableEq R] [IsCancelMulZero R] in
theorem recover_row (c : Chart K X Y J) (A : (X → J) → (X → K) → R)
    (B : (Y → K) → R)
    (h : ∀ a x y, A c.base x * B y = A a (symbols c a x y) * B y) :
    Reads (A c.base) B := by
  intro x i
  obtain ⟨j,hj⟩ := choose_opposite (c.row i) (c.spanning i) x
  let e := fun (k : Y) (y : Y → K) =>
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (changed_inj c x y i (j k)))
  let D := fun (k : Y) (v : K) => A (Function.update c.base i (j k)) (Function.update x i v)
  refine ⟨e,D,?_,?_⟩
  · intro y z hy
    apply hj
    funext k
    have h0 : c.row i (j k) (Function.update x i (x i),y) =
        c.row i (j k) (Function.update x i (x i),z) := congrFun hy k
    rwa [Function.update_eq_self] at h0
  · intro k y v
    have h0 := h (Function.update c.base i (j k)) (Function.update x i v) y
    rw [changed_word] at h0
    exact h0

theorem chart_no_extension [Nonempty X] [Nonempty Y] [NoZeroDivisors R] [CharZero R]
    (c : Chart K X Y J) (d : Chart K Y X L)
    (A : (X → J) → (X → K) → R) (B : (Y → L) → (Y → K) → R)
    (v : (X → K) → (Y → K) → R)
    (hn : ∃ x y, v x y ≠ 0)
    (hp : ∀ a b x y, v x y = A a (symbols c a x y) * B b (symbols d b y x)) :
    (∑ x, ∑ y, v x y) ≠ 0 := by
  have h0 (x : X → K) (y : Y → K) : v x y = A c.base x * B d.base y := by
    simpa using hp c.base d.base x y
  obtain ⟨u,w,hu⟩ := hn
  rw [h0] at hu
  have ha : ∃ u, A c.base u ≠ 0 := ⟨u,left_ne_zero_of_mul hu⟩
  have hb : ∃ w, B d.base w ≠ 0 := ⟨w,right_ne_zero_of_mul hu⟩
  have hr : Reads (A c.base) (B d.base) := by
    apply recover_row c A (B d.base)
    intro a x y
    rw [← h0]
    simpa using hp a d.base x y
  have hs : Reads (B d.base) (A c.base) := by
    apply recover_row d B (A c.base)
    intro b y x
    rw [mul_comm, ← h0, mul_comm (B b _)]
    simpa using hp c.base b x y
  simp_rw [h0]
  exact misses_stopper ha hb hr hs

end ProductTile
