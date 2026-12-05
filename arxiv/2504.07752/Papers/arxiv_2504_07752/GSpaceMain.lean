module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07752.GSpacePointed
public import Papers.arxiv_2504_07752.NeighborlyGMatrix
import Papers.arxiv_2504_07752.PointMutationCells

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Structure Theorems for $f$-, $f^*$-, and $g$-Spaces

Formalization of `thm:f-g`, `thm:f-space-g-space`, `thm:f-space-g-space-pointed`,
`thm:f*-g*`, and `thm:fstar-space-gstar-space-pointed` from Section 1 (`s:intro`, `sec:g-space`) of
Streltsova–Wagner (`arXiv:2504.07752v1`), proved under standard Lean axioms.

## Main declarations

- `GMatrixSpan_eq_GMatSpace`, `finrank_GMatrixSpan`, `mem_GMatrixSpan_iff_all_symm`: equality
  $\mathfrak{G}_{n,r} = \mathfrak{G}_{n,r}^{\mathrm{skew}}$ and dimension formula
  $\lfloor(r+1)/2\rfloor\lfloor(n-r+1)/2\rfloor$ via continuous motion from `cocyclicConfig` to
  `cyclicConfig`, strict positivity (`gMatReal_pos_cocyclicConfig_cyclicConfig`), and
  `lem_basis_of_ne_zero`.
- `thm_f_g`, `thm_fstar_gstar`: bundled Section 1 identities (`thm:f-g`, `thm:f*-g*`).
- `thm_f_space_g_space`: main theorem characterizing $\mathfrak{G}_{n,r}$, $\mathfrak{F}_{n,r}$,
  injectivity of $T_{n,r}$, and $\dim \mathfrak{F}_{n,r} = \dim \mathfrak{G}_{n,r} =
  \lfloor(r+1)/2\rfloor\lfloor(n-r+1)/2\rfloor$ (`thm:f-space-g-space`).
- `thm_f_space_g_space_pointed`: pointed main theorem characterizing $\mathfrak{G}^0_{n,r}$,
  $\mathfrak{F}^0_{n,r}$, and $\dim \mathfrak{F}^0_{n,r} = \dim \mathfrak{G}^0_{n,r} =
  \lfloor(r-1)/2\rfloor\lfloor(n-r+1)/2\rfloor$ (`thm:f-space-g-space-pointed`).
- `thm_fstar_space_gstar_space_pointed`, `thm_fstar_space_gstar_space`: Radon-partition /
  dependency-pattern space theorems characterizing $(\mathfrak{F}^*_{n,r})^0$ and
  $\mathfrak{F}^*_{n,r}$ (`thm:fstar-space-gstar-space-pointed` & Section 1.2).
- `thm_f_space_g_space_cyclic`, `thm_f_space_g_space_pointed_cyclic`,
  `thm_fstar_space_gstar_space_pointed_cyclic`: explicit base-configuration instantiations with
  `cyclicConfig`.
- `witness_main_theorems_nonvacuous`: unconditional non-degenerate witness for `(n = 5, r = 3)`.

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 1.1 (`thm:f-g`, L270–299): `thm_f_g`.
- Section 1.1 (`thm:f-space-g-space`, L312–330) & Section 4 (`sec:g-space`, L716–733):
  `GMatrixSpan_eq_GMatSpace`, `thm_f_space_g_space`, `thm_f_space_g_space_cyclic`.
- Section 1.1 (`thm:f-space-g-space-pointed`, L332–343) & Section 4 (`sec:g-space`, L735–755):
  `thm_f_space_g_space_pointed`, `thm_f_space_g_space_pointed_cyclic`.
- Section 1.2 (`thm:f*-g*`, `thm:fstar-space-gstar-space-pointed`, L385–406):
  `thm_fstar_gstar`, `thm_fstar_space_gstar_space_pointed`, `thm_fstar_space_gstar_space`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

/-! ### 1. Equality $\mathfrak{G}_{n,r} = \mathfrak{G}_{n,r}^{\mathrm{skew}}$ and Dimension -/

section UnpointedGSpace

private lemma mutationChain_step_diff {n r : ℕ}
    {V W : Fin n → Fin r → ℝ} (C : MutationChain V W) :
    ∃ (N : ℕ) (U : ℕ → Fin n → Fin r → ℝ),
      U 0 = V ∧ U N = W ∧
      (∀ t ≤ N, TauCeti.InGeneralPosition (U t)) ∧
      (∀ t < N, ∃ (R : Finset (Fin n)) (hR : R.card = r),
        IsSingleMutation (U t) (U (t + 1)) R hR) := by
  induction C with
  | refl V₀ hV₀ =>
    exact ⟨0, fun _ ↦ V₀, rfl, rfl, fun _ _ ↦ hV₀, fun t ht ↦ (Nat.not_lt_zero t ht).elim⟩
  | @step V₀ U₀ W₀ R hR hmut rest ih =>
    obtain ⟨N, U, h0, hN, hgp, hstep⟩ := ih
    let U' : ℕ → Fin n → Fin r → ℝ
      | 0 => V₀
      | t + 1 => U t
    have hmut' := (isSingleMutation_def _ _ _ _).mp hmut
    refine ⟨N + 1, U', rfl, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simpa [U'] using hN
    · cases t with
      | zero => exact hmut'.1
      | succ t => exact hgp t (Nat.lt_succ_iff.mp ht)
    · cases t with
      | zero =>
        dsimp only [U']
        rw [h0]
        exact ⟨R, hR, hmut⟩
      | succ t => exact hstep t (Nat.lt_succ_iff.mp ht)

/-- For `1 ≤ r ≤ n`, the linear span `GMatrixSpan n r` of all $g$-matrices `gMatReal V W` equals
the full skew-symmetric space `GMatSpace n r` (`thm:f-space-g-space`). -/
theorem GMatrixSpan_eq_GMatSpace {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    GMatrixSpan n r = GMatSpace n r := by
  have hle : GMatrixSpan n r ≤ GMatSpace n r := GMatrixSpan_le_GMatSpace n r
  have : FiniteDimensional ℝ (GMatSpace n r) :=
    FiniteDimensional.of_injective (gMatSpaceEquiv n r).toLinearMap
      (gMatSpaceEquiv n r).injective
  refine Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) ?_)
  rw [finrank_GMatSpace]
  let m : ℕ := ((r + 1) / 2) * ((n - r + 1) / 2)
  let e : Fin m ≃ Fin ((r + 1) / 2) × Fin ((n - r + 1) / 2) :=
    (Fintype.equivFinOfCardEq (by simp [m])).symm
  let tParam : Fin n → ℝ := fun i ↦ (i : ℝ)
  have htMono : StrictMono tParam := fun a b hab ↦ Nat.cast_lt.mpr hab
  let V₀ : Fin n → Fin r → ℝ := cocyclicConfig (r := r) tParam
  let W₀ : Fin n → Fin r → ℝ := cyclicConfig (r := r) tParam
  have hV₀_gp : TauCeti.InGeneralPosition V₀ :=
    inGeneralPosition_cocyclicConfig r htMono.injective
  have hW₀_gp : TauCeti.InGeneralPosition W₀ :=
    inGeneralPosition_cyclicConfig r htMono.injective
  have hC_ne : Nonempty (MutationChain V₀ W₀) := exists_mutationChain hr hrn hV₀_gp hW₀_gp
  obtain ⟨C⟩ := hC_ne
  obtain ⟨N, V, hV0, hVN, hVgp, hVmut⟩ := mutationChain_step_diff C
  let G : ℕ → Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ := fun t ↦ gMatReal (V 0) (V t)
  have hG_mem : ∀ t ≤ N, G t ∈ GMatSpace n r := fun t _ ↦
    mem_GMatSpace_gMatReal n r (V 0) (V t)
  have hG_span : ∀ t ≤ N, G t ∈ GMatrixSpan n r := fun t ht ↦
    gMatReal_mem_GMatrixSpan (hVgp 0 (Nat.zero_le N)) (hVgp t ht)
  let X : ℕ → Fin m → ℝ := fun t i ↦ G t ⟨(e i).1.1, by omega⟩ ⟨(e i).2.1, by omega⟩
  have hX0 : X 0 = 0 := by
    ext i
    simp [X, G, gMatReal_apply, gMat_self]
  have hX_diff : ∀ t < N, ∀ i₁ i₂ : Fin m,
      gMat (V t) (V (t + 1)) ⟨(e i₁).1.1, by omega⟩ ⟨(e i₁).2.1, by omega⟩ = 0 ∨
      gMat (V t) (V (t + 1)) ⟨(e i₂).1.1, by omega⟩ ⟨(e i₂).2.1, by omega⟩ = 0 ∨
      i₁ = i₂ := by
    intro t ht i₁ i₂
    obtain ⟨R, hR, hsm⟩ := hVmut t ht
    obtain ⟨Y, hY⟩ := exists_isMutationCell hr hrn hsm
    let p := (R.filter fun x ↦ Y x = -1).card
    let q := (Rᶜ.filter fun x ↦ Y x = -1).card
    have htype : IsMutationOfType (V t) (V (t + 1)) p q :=
      (isMutationOfType_def (V t) (V (t + 1)) p q).mpr ⟨R, hR, Y, hsm, hY, rfl, rfl⟩
    have hgmat := gMat_eq_of_isMutationOfType hr hrn htype
    by_cases h1 : gMat (V t) (V (t + 1)) ⟨(e i₁).1.1, by omega⟩ ⟨(e i₁).2.1, by omega⟩ = 0
    · exact Or.inl h1
    · by_cases h2 : gMat (V t) (V (t + 1)) ⟨(e i₂).1.1, by omega⟩ ⟨(e i₂).2.1, by omega⟩ = 0
      · exact Or.inr (Or.inl h2)
      · right; right
        rw [hgmat, Matrix.of_apply, singleMutationEntry_def] at h1 h2
        have hj₁ : (e i₁).1.1 = p ∨ (e i₁).1.1 = r - p := by
          by_contra hnot
          push Not at hnot
          exact h1 (by simp [hnot.1, hnot.2])
        have hj₂ : (e i₂).1.1 = p ∨ (e i₂).1.1 = r - p := by
          by_contra hnot
          push Not at hnot
          exact h2 (by simp [hnot.1, hnot.2])
        have hk₁ : (e i₁).2.1 = q ∨ (e i₁).2.1 = n - r - q := by
          by_contra hnot
          push Not at hnot
          exact h1 (by simp [hnot.1, hnot.2])
        have hk₂ : (e i₂).2.1 = q ∨ (e i₂).2.1 = n - r - q := by
          by_contra hnot
          push Not at hnot
          exact h2 (by simp [hnot.1, hnot.2])
        have hj_eq : (e i₁).1 = (e i₂).1 := Fin.ext (by omega)
        have hk_eq : (e i₁).2 = (e i₂).2 := Fin.ext (by omega)
        exact e.injective (Prod.ext hj_eq hk_eq)
  have hXstep : ∀ t, t < N → ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ →
      X (t + 1) i₁ = X t i₁ ∨ X (t + 1) i₂ = X t i₂ := by
    intro t ht i₁ i₂ hne
    have hadd := gMat_add hr hrn (hVgp 0 (Nat.zero_le N))
      (hVgp t (le_of_lt ht)) (hVgp (t + 1) ht)
    rcases hX_diff t ht i₁ i₂ with h1 | h2 | heq
    · left
      have hEntry := congrArg (fun M ↦
        M ⟨(e i₁).1.1, by omega⟩ ⟨(e i₁).2.1, by omega⟩) hadd
      simp only [X, G, gMatReal_apply, Matrix.add_apply] at hEntry ⊢
      rw [← hEntry, h1, add_zero]
    · right
      have hEntry := congrArg (fun M ↦
        M ⟨(e i₂).1.1, by omega⟩ ⟨(e i₂).2.1, by omega⟩) hadd
      simp only [X, G, gMatReal_apply, Matrix.add_apply] at hEntry ⊢
      rw [← hEntry, h2, add_zero]
    · exact (hne heq).elim
  have hXne : ∀ i : Fin m, ∃ t ≤ N, X t i ≠ 0 := by
    intro i
    refine ⟨N, le_refl N, ?_⟩
    have hj_bound : 2 * (e i).1.1 + 1 ≤ r := by omega
    have hk_bound : 2 * (e i).2.1 + 1 ≤ n - r := by omega
    have hpos := gMatReal_pos_cocyclicConfig_cyclicConfig hr hrn htMono htMono
      ⟨(e i).1.1, by omega⟩ ⟨(e i).2.1, by omega⟩ hj_bound hk_bound
    have hX_eq : X N i =
        gMatReal V₀ W₀ ⟨(e i).1.1, by omega⟩ ⟨(e i).2.1, by omega⟩ := by
      simp [X, G, hV0, hVN]
    rw [hX_eq]
    exact ne_of_gt hpos
  obtain ⟨t_idx, _, ht_bounds, hli⟩ := lem_basis_of_atMostOne X hX0 hXstep hXne
  let ψ : (Fin m → ℝ) →ₗ[ℝ] Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ :=
    (GMatSpace n r).subtype.comp
      ((gMatSpaceEquiv n r).symm.toLinearMap.comp
        (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap)
  have hker : LinearMap.ker ψ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    have h1 : ((gMatSpaceEquiv n r).symm ((LinearEquiv.funCongrLeft ℝ ℝ e.symm) x) :
        Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ) =
        ((gMatSpaceEquiv n r).symm ((LinearEquiv.funCongrLeft ℝ ℝ e.symm) y) :
          Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ) := hxy
    have h2 := (gMatSpaceEquiv n r).symm.injective (Subtype.ext h1)
    exact (LinearEquiv.funCongrLeft ℝ ℝ e.symm).injective h2
  have hli_mat : LinearIndependent ℝ (fun i : Fin m ↦ G (t_idx i)) := by
    have hcomp : (fun i : Fin m ↦ G (t_idx i)) = ψ ∘ (fun i : Fin m ↦ X (t_idx i)) := by
      ext i a b
      symm
      have hleN : t_idx i ≤ N := (ht_bounds i).2
      have hmem : G (t_idx i) ∈ GMatSpace n r := hG_mem (t_idx i) hleN
      have heq_coord : (LinearEquiv.funCongrLeft ℝ ℝ e.symm) (X (t_idx i)) =
          gMatSpaceEquiv n r ⟨G (t_idx i), hmem⟩ := by
        ext ⟨p, q⟩
        simp [X]
      change (((gMatSpaceEquiv n r).symm
        ((LinearEquiv.funCongrLeft ℝ ℝ e.symm) (X (t_idx i)))).1 a b) = G (t_idx i) a b
      rw [heq_coord, (gMatSpaceEquiv n r).symm_apply_apply ⟨G (t_idx i), hmem⟩]
    rw [hcomp]
    exact hli.map' ψ hker
  have hspan_le : Submodule.span ℝ (Set.range fun i : Fin m ↦ G (t_idx i)) ≤
      GMatrixSpan n r := by
    rw [Submodule.span_le]
    rintro g ⟨i, rfl⟩
    exact hG_span (t_idx i) (ht_bounds i).2
  calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ G (t_idx i))) :=
        (finrank_span_eq_card hli_mat).symm
    _ ≤ Module.finrank ℝ (GMatrixSpan n r) := Submodule.finrank_mono hspan_le

/-- For `1 ≤ r ≤ n`, a matrix belongs to `GMatrixSpan n r` iff it satisfies the row, column,
and joint reversal skew-symmetries. -/
theorem mem_GMatrixSpan_iff_all_symm {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ) :
    g ∈ GMatrixSpan n r ↔
      (∀ j k, g (Fin.rev j) k = -g j k) ∧ (∀ j k, g j (Fin.rev k) = -g j k) ∧
        (∀ j k, g (Fin.rev j) (Fin.rev k) = g j k) := by
  rw [GMatrixSpan_eq_GMatSpace hr hrn, mem_GMatSpace_iff_all_symm]

/-- For `1 ≤ r ≤ n`, `GMatrixSpan n r` has dimension `((r + 1) / 2) * ((n - r + 1) / 2)`. -/
theorem finrank_GMatrixSpan {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Module.finrank ℝ (GMatrixSpan n r) = ((r + 1) / 2) * ((n - r + 1) / 2) := by
  rw [GMatrixSpan_eq_GMatSpace hr hrn, finrank_GMatSpace]

/-- For `1 ≤ r ≤ n`, the direction of `FMatrixAffineSpan n r` equals the image of
`GMatSpace n r` under `gToFDiffMap n r`. -/
theorem direction_FMatrixAffineSpan_eq {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (FMatrixAffineSpan n r).direction =
      Submodule.map (gToFDiffMap n r) (GMatSpace n r) := by
  rw [direction_FMatrixAffineSpan hr hrn, GMatrixSpan_eq_GMatSpace hr hrn]

/-- For `1 ≤ r ≤ n`, the direction of `FMatrixAffineSpan n r` has dimension
`((r + 1) / 2) * ((n - r + 1) / 2)`. -/
theorem finrank_FMatrixAffineSpan_direction {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Module.finrank ℝ (FMatrixAffineSpan n r).direction =
      ((r + 1) / 2) * ((n - r + 1) / 2) := by
  rw [direction_FMatrixAffineSpan_eq hr hrn, finrank_map_gToFDiffMap_GMatSpace]

/-- For `1 ≤ r ≤ n` and `V₀` in general position, `FMatrixAffineSpan n r` equals
`AffineSubspace.mk' (fMatReal V₀) (Submodule.map (gToFDiffMap n r) (GMatSpace n r))`. -/
theorem FMatrixAffineSpan_eq_mk_GMatSpace {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V₀ : Fin n → Fin r → ℝ} (hV₀ : TauCeti.InGeneralPosition V₀) :
    FMatrixAffineSpan n r =
      AffineSubspace.mk' (fMatReal V₀) (Submodule.map (gToFDiffMap n r) (GMatSpace n r)) := by
  rw [FMatrixAffineSpan_eq_mk' hr hrn hV₀, GMatrixSpan_eq_GMatSpace hr hrn]

/-- Set-level parametrization of `FMatrixAffineSpan n r` as the image of `GMatSpace n r`
under `g ↦ fMatReal V₀ + gToFDiffMap n r g`. -/
theorem coe_FMatrixAffineSpan_eq {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V₀ : Fin n → Fin r → ℝ} (hV₀ : TauCeti.InGeneralPosition V₀) :
    (FMatrixAffineSpan n r : Set (Matrix (Fin r) (Fin (n + 1)) ℝ)) =
      (fun g ↦ fMatReal V₀ + gToFDiffMap n r g) ''
        (GMatSpace n r : Set (Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ)) := by
  rw [FMatrixAffineSpan_eq_mk_GMatSpace hr hrn hV₀]
  ext M
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_map,
    Set.mem_image]
  constructor
  · rintro ⟨g, hg, hdiff⟩
    exact ⟨g, hg, by rw [hdiff, add_sub_cancel]⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, by rw [add_sub_cancel_left]⟩

/-- For `1 ≤ r ≤ n`, the direction of `FStarMatrixAffineSpan n r` equals the image of
`GMatSpace n r` under `gToFStarDiffMap n r`. -/
theorem direction_FStarMatrixAffineSpan_eq {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (FStarMatrixAffineSpan n r).direction =
      Submodule.map (gToFStarDiffMap n r) (GMatSpace n r) := by
  rw [direction_FStarMatrixAffineSpan hr hrn, GMatrixSpan_eq_GMatSpace hr hrn]

/-- For `1 ≤ r ≤ n`, the direction of `FStarMatrixAffineSpan n r` has dimension
`((r + 1) / 2) * ((n - r + 1) / 2)`. -/
theorem finrank_FStarMatrixAffineSpan_direction {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Module.finrank ℝ (FStarMatrixAffineSpan n r).direction =
      ((r + 1) / 2) * ((n - r + 1) / 2) := by
  rw [direction_FStarMatrixAffineSpan_eq hr hrn, finrank_map_gToFStarDiffMap_GMatSpace]

/-- For `1 ≤ r ≤ n` and `V₀` in general position, `FStarMatrixAffineSpan n r` equals
`AffineSubspace.mk' (fStarMatReal V₀) (Submodule.map (gToFStarDiffMap n r) (GMatSpace n r))`. -/
theorem FStarMatrixAffineSpan_eq_mk_GMatSpace {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V₀ : Fin n → Fin r → ℝ} (hV₀ : TauCeti.InGeneralPosition V₀) :
    FStarMatrixAffineSpan n r =
      AffineSubspace.mk' (fStarMatReal V₀)
        (Submodule.map (gToFStarDiffMap n r) (GMatSpace n r)) := by
  rw [FStarMatrixAffineSpan_eq_mk' hr hrn hV₀, GMatrixSpan_eq_GMatSpace hr hrn]

end UnpointedGSpace

/-! ### 2. Bundled Section 1 Main Theorems (`thm:f-g`, `thm:f-space-g-space*`) -/

section MainTheorems

/-- **Theorem `thm:f-g`** (Section 1.1, L270–299): for `1 ≤ r ≤ n` and configurations
`V, W : Fin n → Fin r → ℝ` in general position, `gMat V W` satisfies all three skew-symmetries
(`eq:g-skew`), determines `fPoly W - fPoly V` (`eq:f-poly-g-poly`) and `fCount W s t - fCount V s t`
(`eq:f-g-coefficients`), and satisfies `g(W → V) = -g(V → W)`. -/
theorem thm_f_g {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) :
    (∀ j k, gMat V W (Fin.rev j) k = -gMat V W j k) ∧
    (∀ j k, gMat V W j (Fin.rev k) = -gMat V W j k) ∧
    (∀ j k, gMat V W (Fin.rev j) (Fin.rev k) = gMat V W j k) ∧
    (fPoly W - fPoly V =
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        MvPolynomial.C (gMat V W j k) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) *
          MvPolynomial.X (1 : Fin 2) ^ k.1) ∧
    (fMatReal W - fMatReal V = gToFDiffMap n r (gMatReal V W)) ∧
    (gMat W V = -gMat V W) :=
  ⟨gMat_rev_left, gMat_rev_right, gMat_rev_rev, fPoly_sub_eq_gPoly hr hrn hV hW,
    fMatReal_sub_eq_gToFDiffMap hr hrn hV hW, gMat_swap hr hrn hV hW⟩

/-- **Theorem `thm:f-space-g-space`** (Section 1.1, L312–330): for all `1 ≤ r ≤ n` and every
fixed configuration `V₀ : Fin n → Fin r → ℝ` in general position:
1. `dim 𝔉_{n,r} = dim 𝔊_{n,r} = ⌊(r + 1) / 2⌋ * ⌊(n - r + 1) / 2⌋`;
2. `𝔊_{n,r}` equals the space `GMatSpace n r` of all real `(r + 1) × (n - r + 1)` matrices
   satisfying the skew-symmetries `g_{j,k} = -g_{r-j,k} = -g_{j,n-r-k} = g_{r-j,n-r-k}`;
3. `𝔉_{n,r} = f(V₀) + T_{n,r}(𝔊_{n,r})`, where `T_{n,r} = gToFDiffMap n r` is injective on
   `𝔊_{n,r}` and satisfies `f(W) - f(V) = T_{n,r}(g(V → W))` for all `V, W ∈ 𝒱_{n,r}`. -/
theorem thm_f_space_g_space {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V₀ : Fin n → Fin r → ℝ} (hV₀ : TauCeti.InGeneralPosition V₀) :
    Module.finrank ℝ (FMatrixAffineSpan n r).direction = ((r + 1) / 2) * ((n - r + 1) / 2) ∧
    Module.finrank ℝ (GMatrixSpan n r) = ((r + 1) / 2) * ((n - r + 1) / 2) ∧
    GMatrixSpan n r = GMatSpace n r ∧
    FMatrixAffineSpan n r =
      AffineSubspace.mk' (fMatReal V₀) (Submodule.map (gToFDiffMap n r) (GMatSpace n r)) ∧
    Set.InjOn (gToFDiffMap n r) (GMatSpace n r) ∧
    (∀ V W : Fin n → Fin r → ℝ, TauCeti.InGeneralPosition V → TauCeti.InGeneralPosition W →
      fMatReal W - fMatReal V = gToFDiffMap n r (gMatReal V W)) :=
  ⟨finrank_FMatrixAffineSpan_direction hr hrn,
   finrank_GMatrixSpan hr hrn,
   GMatrixSpan_eq_GMatSpace hr hrn,
   FMatrixAffineSpan_eq_mk_GMatSpace hr hrn hV₀,
   injOn_GMatSpace_gToFDiffMap n r,
   fun _ _ hV hW ↦ fMatReal_sub_eq_gToFDiffMap hr hrn hV hW⟩

/-- **Theorem `thm:f-space-g-space-pointed`** (Section 1.1, L332–343): for all `1 ≤ r ≤ n` and
every fixed pointed configuration `V₀ : Fin n → Fin r → ℝ` in general position:
1. `dim 𝔉⁰_{n,r} = dim 𝔊⁰_{n,r} = ⌊(r - 1) / 2⌋ * ⌊(n - r + 1) / 2⌋`;
2. `𝔊⁰_{n,r} = {g ∈ 𝔊_{n,r} | ∀ k, g_{0,k} = 0}` (`GMatPointedSpace n r`);
3. `𝔉⁰_{n,r} = f(V₀) + T_{n,r}(𝔊⁰_{n,r})`, where `T_{n,r} = gToFDiffMap n r` is injective on
   `𝔊⁰_{n,r}` and satisfies `f(W) - f(V) = T_{n,r}(g(V → W))` for all pointed `V, W ∈ 𝒱⁰_{n,r}`.
-/
theorem thm_f_space_g_space_pointed {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V₀ : Fin n → Fin r → ℝ} (hV₀ : TauCeti.InGeneralPosition V₀) (hV₀p : IsPointed V₀) :
    Module.finrank ℝ (FMatrixPointedAffineSpan n r).direction =
      ((r - 1) / 2) * ((n - r + 1) / 2) ∧
    Module.finrank ℝ (GMatrixPointedSpan n r) = ((r - 1) / 2) * ((n - r + 1) / 2) ∧
    GMatrixPointedSpan n r = GMatPointedSpace n r ∧
    FMatrixPointedAffineSpan n r =
      AffineSubspace.mk' (fMatReal V₀)
        (Submodule.map (gToFDiffMap n r) (GMatPointedSpace n r)) ∧
    Set.InjOn (gToFDiffMap n r) (GMatPointedSpace n r) ∧
    (∀ V W : Fin n → Fin r → ℝ, TauCeti.InGeneralPosition V → TauCeti.InGeneralPosition W →
      IsPointed V → IsPointed W → fMatReal W - fMatReal V = gToFDiffMap n r (gMatReal V W)) :=
  ⟨finrank_FMatrixPointedAffineSpan_direction hr hrn,
   finrank_GMatrixPointedSpan hr hrn,
   GMatrixPointedSpan_eq_GMatPointedSpace hr hrn,
   FMatrixPointedAffineSpan_eq_mk' hr hrn hV₀ hV₀p,
   (injOn_GMatSpace_gToFDiffMap n r).mono (GMatPointedSpace.le_GMatSpace n r),
   fun _ _ hV hW _ _ ↦ fMatReal_sub_eq_gToFDiffMap hr hrn hV hW⟩

/-- **Theorem `thm:f*-g*`** (Section 1.2, L385–392): for `1 ≤ r ≤ n` and `V, W ∈ 𝒱_{n,r}`,
`f^*_W(x, y) - f^*_V(x, y)` is determined by `g(W → V) = -g(V → W)` via both the bivariate
polynomial formula and the injective linear map `S_{n,r} = gToFStarDiffMap n r`. -/
theorem thm_fstar_gstar {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) :
    (fStarPoly W - fStarPoly V =
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        MvPolynomial.C (gMat W V j k) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ k.1 *
          (MvPolynomial.X (0 : Fin 2) + 1) ^ (n - r - k.1) *
          MvPolynomial.X (1 : Fin 2) ^ j.1) ∧
    (fStarMatReal W - fStarMatReal V = gToFStarDiffMap n r (gMatReal V W)) ∧
    Function.Injective (gToFStarDiffMap n r) :=
  ⟨fStarPoly_sub_eq_gPoly hr hrn hV hW,
   fStarMatReal_sub_eq_gToFStarDiffMap hr hrn hV hW,
   gToFStarDiffMap_injective hrn⟩

/-- **Theorem `thm:fstar-space-gstar-space-pointed`** (Section 1.2, L395–406): for all `1 ≤ r ≤ n`
and every fixed pointed configuration `V₀ : Fin n → Fin r → ℝ` in general position:
1. `dim (𝔉^*_{n,r})⁰ = ⌊(r - 1) / 2⌋ * ⌊(n - r + 1) / 2⌋`;
2. `(𝔉^*_{n,r})⁰ = f^*(V₀) + S_{n,r}(𝔊⁰_{n,r})`, where `S_{n,r} = gToFStarDiffMap n r` is
   injective and satisfies `f^*(W) - f^*(V) = S_{n,r}(g(V → W))` for all `V, W ∈ 𝒱_{n,r}`. -/
theorem thm_fstar_space_gstar_space_pointed {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V₀ : Fin n → Fin r → ℝ} (hV₀ : TauCeti.InGeneralPosition V₀) (hV₀p : IsPointed V₀) :
    Module.finrank ℝ (FStarMatrixPointedAffineSpan n r).direction =
      ((r - 1) / 2) * ((n - r + 1) / 2) ∧
    FStarMatrixPointedAffineSpan n r =
      AffineSubspace.mk' (fStarMatReal V₀)
        (Submodule.map (gToFStarDiffMap n r) (GMatPointedSpace n r)) ∧
    Function.Injective (gToFStarDiffMap n r) ∧
    (∀ V W : Fin n → Fin r → ℝ, TauCeti.InGeneralPosition V → TauCeti.InGeneralPosition W →
      fStarMatReal W - fStarMatReal V = gToFStarDiffMap n r (gMatReal V W)) :=
  ⟨finrank_FStarMatrixPointedAffineSpan_direction hr hrn,
   FStarMatrixPointedAffineSpan_eq_mk' hr hrn hV₀ hV₀p,
   gToFStarDiffMap_injective hrn,
   fun _ _ hV hW ↦ fStarMatReal_sub_eq_gToFStarDiffMap hr hrn hV hW⟩

/-- Unpointed dependency-pattern affine space theorem (Section 1.2, L381–382): for `1 ≤ r ≤ n` and
any `V₀ ∈ 𝒱_{n,r}`, `dim 𝔉^*_{n,r} = ⌊(r + 1) / 2⌋ * ⌊(n - r + 1) / 2⌋` and
`𝔉^*_{n,r} = f^*(V₀) + S_{n,r}(𝔊_{n,r})`. -/
theorem thm_fstar_space_gstar_space {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V₀ : Fin n → Fin r → ℝ} (hV₀ : TauCeti.InGeneralPosition V₀) :
    Module.finrank ℝ (FStarMatrixAffineSpan n r).direction =
      ((r + 1) / 2) * ((n - r + 1) / 2) ∧
    FStarMatrixAffineSpan n r =
      AffineSubspace.mk' (fStarMatReal V₀)
        (Submodule.map (gToFStarDiffMap n r) (GMatSpace n r)) ∧
    Function.Injective (gToFStarDiffMap n r) :=
  ⟨finrank_FStarMatrixAffineSpan_direction hr hrn,
   FStarMatrixAffineSpan_eq_mk_GMatSpace hr hrn hV₀,
   gToFStarDiffMap_injective hrn⟩

private lemma isPointed_cyclicConfig {n r : ℕ} (hr : 1 ≤ r) (t : Fin n → ℝ) :
    IsPointed (cyclicConfig (r := r) t) := by
  refine (isPointed_def _).mpr ⟨Pi.single ⟨0, hr⟩ 1, fun i ↦ ?_⟩
  rw [dotProduct_comm, dotProduct_single, mul_one]
  simp [cyclicConfig_apply]

/-- Remark (L345–346) instantiation of `thm:f-space-g-space` at the cyclic configuration
`V_cyclic(t)` for any `StrictMono t : Fin n → ℝ`. -/
theorem thm_f_space_g_space_cyclic {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {t : Fin n → ℝ} (ht : StrictMono t) :
    FMatrixAffineSpan n r =
      AffineSubspace.mk' (fMatReal (cyclicConfig (r := r) t))
        (Submodule.map (gToFDiffMap n r) (GMatSpace n r)) :=
  FMatrixAffineSpan_eq_mk_GMatSpace hr hrn (inGeneralPosition_cyclicConfig r ht.injective)

/-- Remark (L345–346) instantiation of `thm:f-space-g-space-pointed` at the cyclic configuration
`V_cyclic(t)` for any `StrictMono t : Fin n → ℝ`. -/
theorem thm_f_space_g_space_pointed_cyclic {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {t : Fin n → ℝ} (ht : StrictMono t) :
    FMatrixPointedAffineSpan n r =
      AffineSubspace.mk' (fMatReal (cyclicConfig (r := r) t))
        (Submodule.map (gToFDiffMap n r) (GMatPointedSpace n r)) :=
  FMatrixPointedAffineSpan_eq_mk' hr hrn (inGeneralPosition_cyclicConfig r ht.injective)
    (isPointed_cyclicConfig hr t)

/-- Remark (L345–346) instantiation of `thm:fstar-space-gstar-space-pointed` at the cyclic
configuration `V_cyclic(t)` for any `StrictMono t : Fin n → ℝ`. -/
theorem thm_fstar_space_gstar_space_pointed_cyclic {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {t : Fin n → ℝ} (ht : StrictMono t) :
    FStarMatrixPointedAffineSpan n r =
      AffineSubspace.mk' (fStarMatReal (cyclicConfig (r := r) t))
        (Submodule.map (gToFStarDiffMap n r) (GMatPointedSpace n r)) :=
  FStarMatrixPointedAffineSpan_eq_mk' hr hrn (inGeneralPosition_cyclicConfig r ht.injective)
    (isPointed_cyclicConfig hr t)

/-- Unconditional non-degenerate joint-hypothesis witness (`n = 5, r = 3`): exhibits a pointed
configuration `V₀ : Fin 5 → Fin 3 → ℝ` in general position satisfying all hypotheses and positive
dimension claims of `thm_f_space_g_space`, `thm_f_space_g_space_pointed`, and
`thm_fstar_space_gstar_space_pointed`. -/
theorem witness_main_theorems_nonvacuous :
    ∃ V₀ : Fin 5 → Fin 3 → ℝ,
      TauCeti.InGeneralPosition V₀ ∧ IsPointed V₀ ∧
      Module.finrank ℝ (FMatrixAffineSpan 5 3).direction = 2 ∧
      Module.finrank ℝ (FMatrixPointedAffineSpan 5 3).direction = 1 ∧
      Module.finrank ℝ (FStarMatrixPointedAffineSpan 5 3).direction = 1 := by
  let t : Fin 5 → ℝ := fun i ↦ (i : ℝ)
  have ht : StrictMono t := fun a b hab ↦ Nat.cast_lt.mpr hab
  let V₀ : Fin 5 → Fin 3 → ℝ := cyclicConfig (r := 3) t
  have hgp : TauCeti.InGeneralPosition V₀ := inGeneralPosition_cyclicConfig 3 ht.injective
  have hpt : IsPointed V₀ := isPointed_cyclicConfig (by decide : 1 ≤ 3) t
  have h1 := (thm_f_space_g_space (by decide : 1 ≤ 3) (by decide : 3 ≤ 5) hgp).1
  have h2 := (thm_f_space_g_space_pointed (by decide : 1 ≤ 3) (by decide : 3 ≤ 5) hgp hpt).1
  have h3 :=
    (thm_fstar_space_gstar_space_pointed (by decide : 1 ≤ 3) (by decide : 3 ≤ 5) hgp hpt).1
  exact ⟨V₀, hgp, hpt, by simpa using h1, by simpa using h2, by simpa using h3⟩

end MainTheorems

end Papers.arxiv_2504_07752
