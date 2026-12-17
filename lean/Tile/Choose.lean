import Tile.Recover
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.StdBasis

/-! Restrict a spanning set of local linear forms to the opposite side,
    and choose the required recovery coordinates. -/
open Module Submodule
namespace ProductTile
variable {K X Y J : Type} [Field K]

theorem restrict_span (f : J → Dual K ((X → K) × (Y → K)))
    (h : span K (Set.range f) = ⊤) :
    span K (Set.range fun j =>
      (f j).comp (LinearMap.inr K (X → K) (Y → K))) = ⊤ := by
  let incl := LinearMap.inr K (X → K) (Y → K)
  let T := span K (Set.range fun j => (f j).comp incl)
  have hsub (l : Dual K ((X → K) × (Y → K))) (hl : l ∈ span K (Set.range f)) :
      l.comp incl ∈ T := by
    induction hl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      exact subset_span (Set.mem_range_self j)
    | zero => exact T.zero_mem
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | smul a x _ hx => exact T.smul_mem a hx
  apply top_unique
  intro g _
  have hl := hsub (g.comp (LinearMap.snd K (X → K) (Y → K))) (by rw [h]; exact mem_top)
  exact hl

theorem select_reads [Fintype Y] [DecidableEq Y] (f : J → Dual K (Y → K))
    (h : span K (Set.range f) = ⊤) :
    ∃ j : Y → J, Function.Injective (fun y : Y → K => fun k => f (j k) y) := by
  classical
  obtain ⟨b, hb, hspan, hi⟩ := exists_linearIndependent K (Set.range f)
  have ht : ⊤ ≤ span K (Set.range (Subtype.val : b → Dual K (Y → K))) := by
    rw [Subtype.range_coe, hspan,h]
  let base := Basis.mk hi ht
  let e := (Pi.basisFun K Y).dualBasis.indexEquiv base
  have ha (k : Y) : (e k).val ∈ Set.range f := hb (e k).property
  choose j hj using ha
  refine ⟨j, ?_⟩
  intro y y' he
  have hall (l : Dual K (Y → K)) : l y = l y' := by
    have hl : l ∈ span K b := by rw [hspan,h]; exact mem_top
    induction hl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k,hk⟩ := e.surjective ⟨x,hx⟩
      have hf : f (j k) = x := by rw [hj, hk]
      have hp : f (j k) y = f (j k) y' := congrFun he k
      rwa [hf] at hp
    | zero => rfl
    | add x v _ _ hx hv => simp only [LinearMap.add_apply, hx, hv]
    | smul a x _ hx => simp only [LinearMap.smul_apply, hx]
  funext k
  exact hall (LinearMap.proj k)

theorem choose_opposite [Fintype Y] [DecidableEq Y]
    (f : J → Dual K ((X → K) × (Y → K))) (h : span K (Set.range f) = ⊤) (x : X → K) :
    ∃ j : Y → J, Function.Injective (fun y : Y → K => fun k => f (j k) (x,y)) := by
  obtain ⟨j,hj⟩ := select_reads _ (restrict_span f h)
  refine ⟨j, ?_⟩
  intro y y' hy
  apply hj
  funext k
  change f (j k) (0,y) = f (j k) (0,y')
  apply add_left_cancel (a := f (j k) (x,0))
  rw [← map_add, ← map_add]
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using
    (congrFun hy k : f (j k) (x,y) = f (j k) (x,y'))

end ProductTile
