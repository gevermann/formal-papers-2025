module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ben Abdallah, Marwa Ennaceur,
   "Homogeneous Rota--Baxter Operators of Weight~0 on $B(q)$", arXiv:2512.12093 (v1),
   https://arxiv.org/abs/2512.12093. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.NonAssoc.PreLie.Basic
public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import Papers.arxiv_2512_12093.Defs
public import Papers.arxiv_2512_12093.HomogeneousOperators

/-!
# Derived Pre-Lie Structures, Lie Bracket Deformations, and First Cohomology of $B(q)$

Formalization of Appendix A (`Prop. A.1`, `Cor. A.2`, `Sec. A.3`) alongside the cohomological
exhaustiveness claim in Section 1 and `Cor. 2.2` of `arXiv:2512.12093v1`.

## Main declarations

- `Papers.arxiv_2512_12093.blockWittLeftPreLieAlgebra`,
  `Papers.arxiv_2512_12093.blockWittPreLie_mul_basis`,
  `Papers.arxiv_2512_12093.lie_lineOp_L_L`,
  `Papers.arxiv_2512_12093.paperPreLieProd`,
  `Papers.arxiv_2512_12093.paperDeformTerm`,
  `Papers.arxiv_2512_12093.paperDeformTerm_eq_zero_of_ne`: sound bridge from weight-zero Lie
  Rota--Baxter operators on `BlockWitt R q` to `LeftPreLieAlgebra`, explicit critical-line
  formulas, and the vanishing support consequence `Cor. A.2(2)`.
- `Papers.arxiv_2512_12093.offLineDelta02_rb_not_paperPreLieProd`,
  `Papers.arxiv_2512_12093.not_all_rb_eq_paperPreLieProd`,
  `Papers.arxiv_2512_12093.not_leftPreLie_paperPreLieProd_resonant`: refutations of `Prop. A.1`
  for off-line Rota--Baxter operators and resonant constant profiles.
- `Papers.arxiv_2512_12093.not_jacobi_paperDeformedBracket`,
  `Papers.arxiv_2512_12093.delta0_paperDeformTerm_eq_zero`,
  `Papers.arxiv_2512_12093.not_paperDeformTerm_eq_zero_iff`,
  `Papers.arxiv_2512_12093.exists_nonres_deformation_violating_paperEq`: refutations of the
  deformed bracket formula, `Cor. A.2(1)`, and `Cor. A.2(3)`.
- `Papers.arxiv_2512_12093.degreeDeriv₂`,
  `Papers.arxiv_2512_12093.lie_L_zero_one_coeff_zero_one`,
  `Papers.arxiv_2512_12093.degreeDeriv₂_not_mem_range_inner`,
  `Papers.arxiv_2512_12093.firstCohomology_blockWitt_nontrivial`,
  `Papers.arxiv_2512_12093.not_subsingleton_firstCohomology_blockWitt`,
  `Papers.arxiv_2512_12093.cohomology_one_blockWitt_nontrivial`,
  `Papers.arxiv_2512_12093.not_subsingleton_cohomology_one_blockWitt`: construction of the
  outer second-degree derivation on `BlockWitt` and refutation of $H^1(B(q), B(q)) = 0$ for all
  `q : ℂ`.

All results are proved under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2512.12093v1`):
  - Appendix A.1: `blockWittLeftPreLieAlgebra`,
    `blockWittPreLie_mul_basis`, `lie_lineOp_L_L`, `paperPreLieProd`.
  - Appendix A.2: `paperDeformTerm`,
    `paperDeformTerm_eq_zero_of_ne`.
  - Section 1, `Cor. 2.2`, Appendix A.3: `degreeDeriv₂`, `firstCohomology_blockWitt_nontrivial`,
    `cohomology_one_blockWitt_nontrivial`.

## Formalization Notes

- Appendix A.1 (`main.tex:455-467`, `Prop. A.1`): refuted in both the non-resonant and resonant
  regimes by `not_all_rb_eq_paperPreLieProd` and `not_leftPreLie_paperPreLieProd_resonant`.
- Appendix A.2 (`main.tex:480`, `483-500`, `Cor. A.2`): the bracket `{x, y} = [Rx, y] - [Ry, x] +
  [x, y]` violates the Jacobi identity (`not_jacobi_paperDeformedBracket`), `Δ = 0 ↔ g ≡ 0` fails
  (`not_paperDeformTerm_eq_zero_iff`), and non-resonant solutions outside `IsPaperNonresEq` yield
  nontrivial sub-adjacent Lie deformations (`exists_nonres_deformation_violating_paperEq`).
- Section 1, `Cor. 2.2`, Appendix A.3 (`main.tex:85, 183-185, 510`): `H^1(B(q), B(q))` is
  nontrivial for every `q : ℂ` (`cohomology_one_blockWitt_nontrivial`,
  `not_subsingleton_cohomology_one_blockWitt`).
-/

namespace Papers.arxiv_2512_12093

public section

/-! ### 1. Sound Pre-Lie Bridge and Critical-Line Formulas -/

section PreLieBridge

/-- Any weight-zero Lie Rota--Baxter operator `P` on `BlockWitt R q` induces a genuine
`LeftPreLieAlgebra R` structure on `RotaBaxter.LieRotaBaxterPreLie P` with multiplication
`x * y = ⁅P x, y⁆`. -/
@[instance_reducible]
noncomputable def blockWittLeftPreLieAlgebra {R : Type*} [CommRing R] {q : R}
    (P : BlockWitt R q →ₗ[R] BlockWitt R q) [RotaBaxter.IsLieRotaBaxterOp (0 : R) P] :
    LeftPreLieAlgebra R (RotaBaxter.LieRotaBaxterPreLie P) :=
  inferInstance

/-- On basis elements of `BlockWitt R q`, the pre-Lie product induced by `P` evaluates to
`⁅P (L(m, i)), L(n, j)⁆`. -/
theorem blockWittPreLie_mul_basis {R : Type*} [CommRing R] {q : R}
    (P : BlockWitt R q →ₗ[R] BlockWitt R q) (m i n j : ℤ) :
    (RotaBaxter.LieRotaBaxterPreLie.ofLie P).symm
      (RotaBaxter.LieRotaBaxterPreLie.ofLie P (BlockWitt.L R q m i) *
        RotaBaxter.LieRotaBaxterPreLie.ofLie P (BlockWitt.L R q n j)) =
      ⁅P (BlockWitt.L R q m i), BlockWitt.L R q n j⁆ := by
  simp

/-- Action of `⁅BlockWitt.lineOp k k' g (L(m, i)), L(n, j)⁆` on homogeneous generators of
`BlockWitt R q`. -/
theorem lie_lineOp_L_L {R : Type*} [CommRing R] {q : R} (k k' : ℤ) (g : ℤ → R)
    (m i n j : ℤ) :
    ⁅BlockWitt.lineOp (R := R) (q := q) k k' g (BlockWitt.L R q m i), BlockWitt.L R q n j⁆ =
      if m = -k then
        (g i * ((n : R) * (((i + k' : ℤ) : R) + q))) • BlockWitt.L R q n (i + j + k')
      else 0 := by
  rw [BlockWitt.lineOp_L]
  split_ifs with hm
  · rw [smul_lie, BlockWitt.lie_L_L, zero_add, Int.cast_zero, zero_mul, sub_zero, smul_smul,
      show i + k' + j = i + j + k' by omega]
  · simp

/-- Bilinear product on `BlockWitt R q` printed in `Prop. A.1` (`main.tex:458-463`), sending
`(L(m, i), L(n, j))` to `g(i) n (i + k' + q) L(n, i + j + k')` if `m = -k` and `0` otherwise. -/
noncomputable def paperPreLieProd {R : Type*} [CommRing R] (q : R) (k k' : ℤ) (g : ℤ → R) :
    BlockWitt R q →ₗ[R] BlockWitt R q →ₗ[R] BlockWitt R q :=
  BlockWitt.liftL fun m i ↦ BlockWitt.liftL fun n j ↦
    if m = -k then
      (g i * ((n : R) * (((i + k' : ℤ) : R) + q))) • BlockWitt.L R q n (i + j + k')
    else 0

/-- Definitional unfolding of `paperPreLieProd`. -/
theorem paperPreLieProd_def {R : Type*} [CommRing R] (q : R) (k k' : ℤ) (g : ℤ → R) :
    paperPreLieProd q k k' g =
      BlockWitt.liftL fun m i ↦ BlockWitt.liftL fun n j ↦
        if m = -k then
          (g i * ((n : R) * (((i + k' : ℤ) : R) + q))) • BlockWitt.L R q n (i + j + k')
        else 0 := by
  rfl

/-- Evaluation of `paperPreLieProd` on homogeneous basis generators `L(m, i)` and `L(n, j)`. -/
@[simp, grind =] theorem paperPreLieProd_L_L {R : Type*} [CommRing R] {q : R} (k k' : ℤ)
    (g : ℤ → R) (m i n j : ℤ) :
    paperPreLieProd q k k' g (BlockWitt.L R q m i) (BlockWitt.L R q n j) =
      if m = -k then
        (g i * ((n : R) * (((i + k' : ℤ) : R) + q))) • BlockWitt.L R q n (i + j + k')
      else 0 := by
  simp [paperPreLieProd_def]

/-- Deformation term `Δ((m, i), (n, j))` from `Cor. A.2` (`main.tex:490-493`), equal to the
skew-symmetrization of `paperPreLieProd` on basis generators. -/
noncomputable def paperDeformTerm {R : Type*} [CommRing R] (q : R) (k k' : ℤ) (g : ℤ → R)
    (m i n j : ℤ) : BlockWitt R q :=
  paperPreLieProd q k k' g (BlockWitt.L R q m i) (BlockWitt.L R q n j) -
    paperPreLieProd q k k' g (BlockWitt.L R q n j) (BlockWitt.L R q m i)

/-- Definitional unfolding of `paperDeformTerm`. -/
theorem paperDeformTerm_def {R : Type*} [CommRing R] (q : R) (k k' : ℤ) (g : ℤ → R) :
    paperDeformTerm (R := R) q k k' g = fun m i n j ↦
      paperPreLieProd q k k' g (BlockWitt.L R q m i) (BlockWitt.L R q n j) -
        paperPreLieProd q k k' g (BlockWitt.L R q n j) (BlockWitt.L R q m i) := by
  rfl

/-- Evaluation formula for `paperDeformTerm`. -/
@[simp, grind =] theorem paperDeformTerm_apply {R : Type*} [CommRing R] (q : R) (k k' : ℤ)
    (g : ℤ → R) (m i n j : ℤ) :
    paperDeformTerm q k k' g m i n j =
      paperPreLieProd q k k' g (BlockWitt.L R q m i) (BlockWitt.L R q n j) -
        paperPreLieProd q k k' g (BlockWitt.L R q n j) (BlockWitt.L R q m i) := by
  rfl

/-- Soundness of `Cor. A.2(2)` (`main.tex:497`): `paperDeformTerm` vanishes whenever neither `m`
nor `n` lies on the critical line `-k`. -/
theorem paperDeformTerm_eq_zero_of_ne {R : Type*} [CommRing R] (q : R) (k k' : ℤ) (g : ℤ → R)
    {m i n j : ℤ} (hm : m ≠ -k) (hn : n ≠ -k) :
    paperDeformTerm q k k' g m i n j = 0 := by
  simp [hm, hn]

end PreLieBridge

/-! ### 2. Refutations of `Proposition A.1` -/

section RefutePropA1

private def offLineDelta02Profile : ℤ × ℤ → ℂ :=
  fun p ↦ if p = (0, -2) then 1 else 0

private lemma offLineDelta02_isShiftedRBEq :
    BlockWitt.IsShiftedRBEq (1 : ℂ) 1 0 offLineDelta02Profile := by
  rw [BlockWitt.isShiftedRBEq_iff]
  intro m i n j
  by_cases hm : (m, i) = (0, -2) <;> by_cases hn : (n, j) = (0, -2)
  · rcases Prod.mk.inj hm with ⟨rfl, rfl⟩; rcases Prod.mk.inj hn with ⟨rfl, rfl⟩
    simp [offLineDelta02Profile]
  · rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
    have hn' : ¬(n = 0 ∧ j = -2) := fun ⟨h1, h2⟩ ↦ hn (by simp [h1, h2])
    simp only [offLineDelta02Profile, ↓reduceIte, hn', mul_zero, zero_mul, add_zero, one_mul,
      Prod.ext_iff, add_eq_left]
    split_ifs with h
    · have hn_eq : n = -1 := by omega
      have hj0 : j = 0 := h.2
      subst hn_eq hj0; norm_num
    · simp
  · rcases Prod.mk.inj hn with ⟨rfl, rfl⟩
    have hm' : ¬(m = 0 ∧ i = -2) := fun ⟨h1, h2⟩ ↦ hm (by simp [h1, h2])
    simp only [offLineDelta02Profile, ↓reduceIte, hm', zero_mul, zero_add, one_mul, Prod.ext_iff]
    split_ifs with h
    · have hm_eq : m = -1 := by omega
      have hi0 : i = 0 := by omega
      subst hm_eq hi0; norm_num
    · simp
  · simp [offLineDelta02Profile, hm, hn]

/-- Explicit counterexample witness to `Prop. A.1`: at `q = 1, k = 1, k' = 0`, the off-line
homogeneous operator `homOp 1 0 (fun p ↦ if p = (0, -2) then 1 else 0)` is a weight-zero Lie
Rota--Baxter operator on `BlockWitt ℂ 1`, yet its induced pre-Lie product is not equal to
`paperPreLieProd 1 1 0 g` for any `g : ℤ → ℂ`. -/
theorem offLineDelta02_rb_not_paperPreLieProd :
    let R := BlockWitt.homOp (R := ℂ) (q := (1 : ℂ)) 1 0
      (fun p ↦ if p = (0, -2) then 1 else 0)
    BlockWitt.IsHomogeneousOfDegree 1 0 R ∧
    RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) R ∧
    ¬ ∃ g : ℤ → ℂ, ∀ m i n j : ℤ,
      ⁅R (BlockWitt.L ℂ 1 m i), BlockWitt.L ℂ 1 n j⁆ =
        paperPreLieProd 1 1 0 g (BlockWitt.L ℂ 1 m i) (BlockWitt.L ℂ 1 n j) := by
  dsimp only
  refine ⟨BlockWitt.isHomogeneousOfDegree_homOp 1 0 _, ?_, ?_⟩
  · rw [BlockWitt.isLieRotaBaxterOp_zero_homOp_iff]
    exact offLineDelta02_isShiftedRBEq
  · rintro ⟨g, hg⟩
    have hval := hg 0 (-2) 1 0
    simp only [BlockWitt.homOp_L, reduceIte, one_smul, BlockWitt.lie_L_L, paperPreLieProd_L_L,
      show (0 : ℤ) ≠ -1 by omega, add_zero, zero_add] at hval
    have hc : ((1 : ℤ) : ℂ) * (((-2 : ℤ) : ℂ) + 1) - ((1 : ℤ) : ℂ) * (((0 : ℤ) : ℂ) + 1) =
        (-2 : ℂ) := by
      push_cast; ring
    have hzero : (0 : BlockWitt ℂ 1) = (0 : ℂ) • BlockWitt.L ℂ 1 (1 + 1) (-2) := by simp
    rw [hc, hzero, BlockWitt.smul_L_eq_smul_L_iff] at hval
    norm_num at hval

/-- Refutation of `Prop. A.1` (`main.tex:455-467`): not every homogeneous weight-zero Lie
Rota--Baxter operator `R` of degree `(k, k')` induces a pre-Lie product of the critical-line form
`paperPreLieProd q k k' g`. -/
theorem not_all_rb_eq_paperPreLieProd :
    ¬ ∀ (q : ℂ) (k k' : ℤ) (R : BlockWitt ℂ q →ₗ[ℂ] BlockWitt ℂ q),
      BlockWitt.IsHomogeneousOfDegree k k' R →
      RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) R →
      ∃ g : ℤ → ℂ, ∀ m i n j : ℤ,
        ⁅R (BlockWitt.L ℂ q m i), BlockWitt.L ℂ q n j⁆ =
          paperPreLieProd q k k' g (BlockWitt.L ℂ q m i) (BlockWitt.L ℂ q n j) := by
  intro hall
  obtain ⟨hH, hRB, hno⟩ := offLineDelta02_rb_not_paperPreLieProd
  exact hno (hall 1 1 0 _ hH hRB)

/-- Refutation of the resonant case of `Prop. A.1` (`main.tex:465`): at `q = 0, k = 1, k' = 0`
(`q = k'`) with constant profile `g _ = 1`, `paperPreLieProd (0 : ℂ) 1 0 g` fails the left pre-Lie
identity on `L(-1, 1), L(-1, 0), L(1, 0)` (the associator difference equals `-L(1, 1) ≠ 0`). -/
theorem not_leftPreLie_paperPreLieProd_resonant :
    let g : ℤ → ℂ := fun _ ↦ 1
    let mul := paperPreLieProd (0 : ℂ) 1 0 g
    let x := BlockWitt.L ℂ 0 (-1) 1
    let y := BlockWitt.L ℂ 0 (-1) 0
    let z := BlockWitt.L ℂ 0 1 0
    mul (mul x y) z - mul x (mul y z) ≠ mul (mul y x) z - mul y (mul x z) := by
  dsimp only
  have hxy : paperPreLieProd (0 : ℂ) 1 0 (fun _ ↦ 1) (BlockWitt.L ℂ 0 (-1) 1)
      (BlockWitt.L ℂ 0 (-1) 0) = -BlockWitt.L ℂ 0 (-1) 1 := by simp
  have hyz : paperPreLieProd (0 : ℂ) 1 0 (fun _ ↦ 1) (BlockWitt.L ℂ 0 (-1) 0)
      (BlockWitt.L ℂ 0 1 0) = 0 := by simp
  have hyx : paperPreLieProd (0 : ℂ) 1 0 (fun _ ↦ 1) (BlockWitt.L ℂ 0 (-1) 0)
      (BlockWitt.L ℂ 0 (-1) 1) = 0 := by simp
  have hxz : paperPreLieProd (0 : ℂ) 1 0 (fun _ ↦ 1) (BlockWitt.L ℂ 0 (-1) 1)
      (BlockWitt.L ℂ 0 1 0) = BlockWitt.L ℂ 0 1 1 := by simp
  have hxyz : paperPreLieProd (0 : ℂ) 1 0 (fun _ ↦ 1) (-BlockWitt.L ℂ 0 (-1) 1)
      (BlockWitt.L ℂ 0 1 0) = -BlockWitt.L ℂ 0 1 1 := by
    rw [map_neg, LinearMap.neg_apply, hxz]
  have hyxz : paperPreLieProd (0 : ℂ) 1 0 (fun _ ↦ 1) (BlockWitt.L ℂ 0 (-1) 0)
      (BlockWitt.L ℂ 0 1 1) = 0 := by simp
  rw [hxy, hyz, hyx, hxz, hxyz, hyxz]
  simp only [map_zero, LinearMap.zero_apply, sub_zero]
  exact neg_ne_zero.mpr (BlockWitt.L_ne_zero 1 1)

end RefutePropA1

/-! ### 3. Refutations of `Corollary A.2` -/

section RefuteCorA2

/-- Refutation of the deformed Lie bracket formula in `main.tex:480`: at `q = 1`, the
degree-`(0, 0)` operator `R := BlockWitt.lineOp 0 0 (fun i ↦ if i = 0 then 1 else 0)` is a
homogeneous weight-zero Lie Rota--Baxter operator, yet `br x y := ⁅R x, y⁆ - ⁅R y, x⁆ + ⁅x, y⁆`
fails the Jacobi identity on `L(1, 0), L(-1, 0), L(1, 1)` (the cyclic Jacobi sum equals
`(-2 : ℂ) • L(1, 1) ≠ 0`). -/
theorem not_jacobi_paperDeformedBracket :
    let R := BlockWitt.lineOp (R := ℂ) (q := (1 : ℂ)) 0 0 (fun i ↦ if i = 0 then 1 else 0)
    let br : BlockWitt ℂ 1 → BlockWitt ℂ 1 → BlockWitt ℂ 1 :=
      fun x y ↦ ⁅R x, y⁆ - ⁅R y, x⁆ + ⁅x, y⁆
    let x := BlockWitt.L ℂ 1 1 0
    let y := BlockWitt.L ℂ 1 (-1) 0
    let z := BlockWitt.L ℂ 1 1 1
    BlockWitt.IsHomogeneousOfDegree 0 0 R ∧
    RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) R ∧
    br (br x y) z + br (br y z) x + br (br z x) y ≠ 0 := by
  dsimp only
  let g : ℤ → ℂ := fun i ↦ if i = 0 then 1 else 0
  let R := BlockWitt.lineOp (R := ℂ) (q := (1 : ℂ)) 0 0 g
  let br : BlockWitt ℂ 1 → BlockWitt ℂ 1 → BlockWitt ℂ 1 :=
    fun x y ↦ ⁅R x, y⁆ - ⁅R y, x⁆ + ⁅x, y⁆
  change BlockWitt.IsHomogeneousOfDegree 0 0 R ∧
    RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) R ∧
    br (br (BlockWitt.L ℂ 1 1 0) (BlockWitt.L ℂ 1 (-1) 0)) (BlockWitt.L ℂ 1 1 1) +
      br (br (BlockWitt.L ℂ 1 (-1) 0) (BlockWitt.L ℂ 1 1 1)) (BlockWitt.L ℂ 1 1 0) +
      br (br (BlockWitt.L ℂ 1 1 1) (BlockWitt.L ℂ 1 1 0)) (BlockWitt.L ℂ 1 (-1) 0) ≠ 0
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [R]; rw [BlockWitt.lineOp_def]; exact BlockWitt.isHomogeneousOfDegree_homOp 0 0 _
  · dsimp only [R]
    rw [BlockWitt.lineOp_def, BlockWitt.isLieRotaBaxterOp_zero_homOp_iff,
      BlockWitt.isShiftedRBEq_iff]
    intro m i n j
    by_cases hm : m = 0 <;> by_cases hn : n = 0
    · subst hm hn; simp [BlockWitt.lineProfile_apply]
    · subst hm; simp [BlockWitt.lineProfile_apply, hn]
    · subst hn; simp [BlockWitt.lineProfile_apply, hm]
    · simp [BlockWitt.lineProfile_apply, hm, hn]
  · have hxy : br (BlockWitt.L ℂ 1 1 0) (BlockWitt.L ℂ 1 (-1) 0) =
        (-2 : ℂ) • BlockWitt.L ℂ 1 0 0 := by
      simp only [br, R, g, BlockWitt.lineOp_L, neg_zero, one_ne_zero, ↓reduceIte,
        show (-1 : ℤ) ≠ 0 by omega, zero_lie, sub_self, zero_add, BlockWitt.lie_L_L]
      have hc : ((-1 : ℤ) : ℂ) * (((0 : ℤ) : ℂ) + 1) - ((1 : ℤ) : ℂ) * (((0 : ℤ) : ℂ) + 1) =
          (-2 : ℂ) := by push_cast; ring
      rw [hc]; rfl
    have hyz : br (BlockWitt.L ℂ 1 (-1) 0) (BlockWitt.L ℂ 1 1 1) =
        (3 : ℂ) • BlockWitt.L ℂ 1 0 1 := by
      simp only [br, R, g, BlockWitt.lineOp_L, neg_zero, show (-1 : ℤ) ≠ 0 by omega, ↓reduceIte,
        one_ne_zero, zero_lie, sub_self, zero_add, BlockWitt.lie_L_L]
      have hc : ((1 : ℤ) : ℂ) * (((0 : ℤ) : ℂ) + 1) - ((-1 : ℤ) : ℂ) * (((1 : ℤ) : ℂ) + 1) =
          (3 : ℂ) := by push_cast; ring
      rw [hc]; rfl
    have hzx : br (BlockWitt.L ℂ 1 1 1) (BlockWitt.L ℂ 1 1 0) = BlockWitt.L ℂ 1 2 1 := by
      simp only [br, R, g, BlockWitt.lineOp_L, neg_zero, one_ne_zero, ↓reduceIte, zero_lie,
        sub_self, zero_add, BlockWitt.lie_L_L]
      have hc : ((1 : ℤ) : ℂ) * (((1 : ℤ) : ℂ) + 1) - ((1 : ℤ) : ℂ) * (((0 : ℤ) : ℂ) + 1) =
          (1 : ℂ) := by push_cast; ring
      rw [hc, one_smul]; rfl
    have hxyz : br ((-2 : ℂ) • BlockWitt.L ℂ 1 0 0) (BlockWitt.L ℂ 1 1 1) =
        (-4 : ℂ) • BlockWitt.L ℂ 1 1 1 := by
      simp only [br, R, g, map_smul, BlockWitt.lineOp_L, neg_zero, ↓reduceIte, one_smul,
        one_ne_zero, zero_lie, sub_zero, smul_lie, BlockWitt.lie_L_L, zero_add]
      have hc : ((1 : ℤ) : ℂ) * (((0 : ℤ) : ℂ) + 1) - ((0 : ℤ) : ℂ) * (((1 : ℤ) : ℂ) + 1) =
          (1 : ℂ) := by push_cast; ring
      rw [hc, one_smul, ← add_smul]; norm_num
    have hyzx : br ((3 : ℂ) • BlockWitt.L ℂ 1 0 1) (BlockWitt.L ℂ 1 1 0) =
        (6 : ℂ) • BlockWitt.L ℂ 1 1 1 := by
      simp only [br, R, g, map_smul, BlockWitt.lineOp_L, neg_zero, ↓reduceIte, one_ne_zero,
        zero_smul, smul_zero, zero_lie, sub_self, zero_add, smul_lie,
        BlockWitt.lie_L_L, zero_add]
      have hc : ((1 : ℤ) : ℂ) * (((1 : ℤ) : ℂ) + 1) - ((0 : ℤ) : ℂ) * (((0 : ℤ) : ℂ) + 1) =
          (2 : ℂ) := by push_cast; ring
      rw [hc, smul_smul]; norm_num
    have hzxy : br (BlockWitt.L ℂ 1 2 1) (BlockWitt.L ℂ 1 (-1) 0) =
        (-4 : ℂ) • BlockWitt.L ℂ 1 1 1 := by
      simp only [br, R, g, BlockWitt.lineOp_L, neg_zero, show (2 : ℤ) ≠ 0 by omega, ↓reduceIte,
        show (-1 : ℤ) ≠ 0 by omega, zero_lie, sub_self, zero_add, BlockWitt.lie_L_L]
      have hc : ((-1 : ℤ) : ℂ) * (((1 : ℤ) : ℂ) + 1) - ((2 : ℤ) : ℂ) * (((0 : ℤ) : ℂ) + 1) =
          (-4 : ℂ) := by push_cast; ring
      rw [hc]; rfl
    rw [hxy, hyz, hzx, hxyz, hyzx, hzxy, ← add_smul, ← add_smul]
    have hcoeff : (-4 : ℂ) + 6 + (-4 : ℂ) = -2 := by norm_num
    rw [hcoeff]
    intro h0
    have h0' : (-2 : ℂ) • BlockWitt.L ℂ 1 1 1 = (0 : ℂ) • BlockWitt.L ℂ 1 1 1 := by simpa using h0
    rw [BlockWitt.smul_L_eq_smul_L_iff] at h0'
    norm_num at h0'

/-- Witness for `not_paperDeformTerm_eq_zero_iff`: at `q = 0, k = 0, k' = 0`, the nonzero delta
profile `g(i) = δ_{i, 0}` produces identically vanishing `paperDeformTerm 0 0 0 g`. -/
theorem delta0_paperDeformTerm_eq_zero :
    let g : ℤ → ℂ := fun i ↦ if i = 0 then 1 else 0
    g ≠ 0 ∧ ∀ m i n j : ℤ, paperDeformTerm (0 : ℂ) 0 0 g m i n j = 0 := by
  dsimp only
  refine ⟨fun h ↦ by simpa using congrFun h 0, fun m i n j ↦ ?_⟩
  simp only [paperDeformTerm_apply, paperPreLieProd_L_L, neg_zero]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

/-- Refutation of `Cor. A.2(1)` (`main.tex:496`): `paperDeformTerm q k k' g = 0` does not imply
`g = 0`. -/
theorem not_paperDeformTerm_eq_zero_iff :
    ¬ ∀ (q : ℂ) (k k' : ℤ) (g : ℤ → ℂ),
      (∀ m i n j : ℤ, paperDeformTerm q k k' g m i n j = 0) ↔ g = 0 := by
  intro hall
  obtain ⟨hg_ne, hg_zero⟩ := delta0_paperDeformTerm_eq_zero
  exact hg_ne ((hall 0 0 0 (fun i ↦ if i = 0 then 1 else 0)).mp hg_zero)

private lemma int_add_half_ne_zero (i : ℤ) : (i : ℂ) + (1 / 2 : ℂ) ≠ 0 := by
  intro hi
  have h2 : ((2 * i + 1 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (2 : ℂ) * hi
  have hz : 2 * i + 1 = 0 := Int.cast_eq_zero.mp h2
  omega

/-- Refutation of `Cor. A.2(3)` (`main.tex:498`): at `q = 1/2, k = 1, k' = 0`, the profile
`g(i) = 1 / (i + 1/2)` defines a genuine weight-zero Lie Rota--Baxter operator `P = lineOp 1 0 g`
on `BlockWitt ℂ (1/2)` whose sub-adjacent Lie bracket on
`SubAdjacentLie (RotaBaxter.LieRotaBaxterPostLie 0 P)` is nonzero, yet
`¬ IsPaperNonresEq (1/2) 0 g`. -/
theorem exists_nonres_deformation_violating_paperEq :
    ∃ (q : ℂ) (k k' : ℤ) (g : ℤ → ℂ)
      (_ : RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) (BlockWitt.lineOp (R := ℂ) (q := q) k k' g)),
      q ≠ (k' : ℂ) ∧ k ≠ 0 ∧
      (∃ x y : SubAdjacentLie
        (RotaBaxter.LieRotaBaxterPostLie (0 : ℂ) (BlockWitt.lineOp (R := ℂ) (q := q) k k' g)),
        ⁅x, y⁆ ≠ 0) ∧
      ¬ BlockWitt.IsPaperNonresEq q k' g := by
  let g : ℤ → ℂ := fun i ↦ 1 / ((i : ℂ) + (1 / 2 : ℂ))
  let P := BlockWitt.lineOp (R := ℂ) (q := (1 / 2 : ℂ)) 1 0 g
  have hP : RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) P := by
    rw [BlockWitt.isLieRotaBaxterOp_zero_lineOp_iff (by norm_num : (1 : ℤ) ≠ 0),
      BlockWitt.isLineRBEq_iff]
    intro i j
    simp only [g, add_zero, mul_one_div_cancel (int_add_half_ne_zero i),
      mul_one_div_cancel (int_add_half_ne_zero j), sub_self, mul_zero]
  refine ⟨1 / 2, 1, 0, g, hP, by norm_num, by norm_num, ?_, ?_⟩
  · let x : SubAdjacentLie (RotaBaxter.LieRotaBaxterPostLie (0 : ℂ) P) :=
      SubAdjacentLie.ofSubAdjacent
        (RotaBaxter.LieRotaBaxterPostLie.ofLie (0 : ℂ) P (BlockWitt.L ℂ (1 / 2) (-1) 0))
    let y : SubAdjacentLie (RotaBaxter.LieRotaBaxterPostLie (0 : ℂ) P) :=
      SubAdjacentLie.ofSubAdjacent
        (RotaBaxter.LieRotaBaxterPostLie.ofLie (0 : ℂ) P (BlockWitt.L ℂ (1 / 2) 1 0))
    refine ⟨x, y, fun h0 ↦ ?_⟩
    have hval := congrArg (fun z : SubAdjacentLie (RotaBaxter.LieRotaBaxterPostLie (0 : ℂ) P) ↦
      (RotaBaxter.LieRotaBaxterPostLie.ofLie (0 : ℂ) P).symm
        (SubAdjacentLie.ofSubAdjacent.symm z)) h0
    rw [RotaBaxter.LieRotaBaxterPostLie.symm_subAdjacent_lie] at hval
    simp only [x, y, Equiv.symm_apply_apply, zero_smul, add_zero, P,
      BlockWitt.lineOp_L, ↓reduceIte, show (1 : ℤ) ≠ -1 by omega, lie_zero, smul_lie,
      BlockWitt.lie_L_L] at hval
    have hsc : g 0 * (((1 : ℤ) : ℂ) * (((0 : ℤ) : ℂ) + 1 / 2) -
        ((0 : ℤ) : ℂ) * (((0 : ℤ) : ℂ) + 1 / 2)) = 1 := by
      simp only [g]
      norm_num
    rw [smul_smul, hsc, one_smul] at hval
    exact BlockWitt.L_ne_zero (0 + 1) (0 + 0) hval
  · rw [BlockWitt.isPaperNonresEq_iff]
    intro heq
    have h10 := heq 1 0
    simp only [g] at h10
    norm_num at h10

end RefuteCorA2

/-! ### 4. Outer Second-Degree Derivation and Nontriviality of $H^1(B(q), B(q))$ -/

section FirstCohomology

private lemma degreeDeriv₂_leibniz {R : Type*} [CommRing R] (q : R) (a b : BlockWitt R q) :
    let D : BlockWitt R q →ₗ[R] BlockWitt R q :=
      BlockWitt.liftL fun m i ↦ (i : R) • BlockWitt.L R q m i
    D ⁅a, b⁆ = ⁅a, D b⁆ - ⁅b, D a⁆ := by
  let D : BlockWitt R q →ₗ[R] BlockWitt R q :=
    BlockWitt.liftL fun m i ↦ (i : R) • BlockWitt.L R q m i
  let lhs : BlockWitt R q →ₗ[R] BlockWitt R q →ₗ[R] BlockWitt R q :=
    LinearMap.mk₂ R (fun u v ↦ D ⁅u, v⁆)
      (fun _ _ _ ↦ by simp only [add_lie, map_add])
      (fun _ _ _ ↦ by simp only [smul_lie, map_smul])
      (fun _ _ _ ↦ by simp only [lie_add, map_add])
      (fun _ _ _ ↦ by simp only [lie_smul, map_smul])
  let rhs : BlockWitt R q →ₗ[R] BlockWitt R q →ₗ[R] BlockWitt R q :=
    LinearMap.mk₂ R (fun u v ↦ ⁅u, D v⁆ - ⁅v, D u⁆)
      (fun _ _ _ ↦ by simp only [add_lie, lie_add, map_add]; abel)
      (fun _ _ _ ↦ by simp only [smul_lie, lie_smul, map_smul, smul_sub])
      (fun _ _ _ ↦ by simp only [lie_add, add_lie, map_add]; abel)
      (fun _ _ _ ↦ by simp only [lie_smul, smul_lie, map_smul, smul_sub])
  have heq : lhs = rhs := BlockWitt.bilinearMap_ext_L fun m i n j ↦ by
    simp only [lhs, rhs, LinearMap.mk₂_apply, D, BlockWitt.lie_L_L, map_smul, BlockWitt.liftL_L,
      lie_smul, smul_smul, show n + m = m + n by omega, show j + i = i + j by omega, ← sub_smul]
    congr 1
    push_cast
    ring
  exact DFunLike.congr_fun (DFunLike.congr_fun heq a) b

/-- Second-degree grading derivation `D₂(L(m, i)) = i • L(m, i)` on `BlockWitt R q`. -/
noncomputable def degreeDeriv₂ {R : Type*} [CommRing R] (q : R) :
    LieDerivation R (BlockWitt R q) (BlockWitt R q) where
  toLinearMap := BlockWitt.liftL fun m i ↦ (i : R) • BlockWitt.L R q m i
  leibniz' := degreeDeriv₂_leibniz q

/-- Definitional unfolding of the underlying linear map of `degreeDeriv₂`. -/
theorem degreeDeriv₂_toLinearMap_def {R : Type*} [CommRing R] (q : R) :
    (degreeDeriv₂ q : BlockWitt R q →ₗ[R] BlockWitt R q) =
      BlockWitt.liftL fun m i ↦ (i : R) • BlockWitt.L R q m i := by
  rfl

/-- Evaluation of `degreeDeriv₂ q` on a homogeneous generator `L(m, i)`. -/
@[simp, grind =] theorem degreeDeriv₂_L {R : Type*} [CommRing R] (q : R) (m i : ℤ) :
    degreeDeriv₂ q (BlockWitt.L R q m i) = (i : R) • BlockWitt.L R q m i := by
  change (degreeDeriv₂ q : BlockWitt R q →ₗ[R] BlockWitt R q) (BlockWitt.L R q m i) = _
  rw [degreeDeriv₂_toLinearMap_def, BlockWitt.liftL_L]

/-- For every `m : BlockWitt R q`, the `(0, 1)`-coordinate of `⁅L(0, 1), m⁆` is zero. -/
theorem lie_L_zero_one_coeff_zero_one {R : Type*} [CommRing R] (q : R) (m : BlockWitt R q) :
    (⁅BlockWitt.L R q 0 1, m⁆).coeff (0, 1) = 0 := by
  let φ : BlockWitt R q →ₗ[R] R :=
    { toFun := fun x ↦ (⁅BlockWitt.L R q 0 1, x⁆).coeff (0, 1)
      map_add' := fun x y ↦ by simp only [lie_add, BlockWitt.add_coeff, Finsupp.coe_add,
        Pi.add_apply]
      map_smul' := fun c x ↦ by simp only [lie_smul, BlockWitt.smul_coeff, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hzero : φ = 0 := BlockWitt.linearMap_ext_L fun n j ↦ by
    change (⁅BlockWitt.L R q 0 1, BlockWitt.L R q n j⁆).coeff (0, 1) = 0
    rw [BlockWitt.lie_L_L, zero_add, BlockWitt.smul_coeff, BlockWitt.coeff_L,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hn : n = 0
    · subst hn; simp
    · have hne : (n, 1 + j) ≠ (0, 1) := fun h ↦ hn (Prod.mk.inj h).1
      rw [Finsupp.single_eq_of_ne' hne, mul_zero]
  exact DFunLike.congr_fun hzero m

/-- For every `q : ℂ`, the second-degree derivation `degreeDeriv₂ q` is not an inner derivation of
`BlockWitt ℂ q`. -/
theorem degreeDeriv₂_not_mem_range_inner (q : ℂ) :
    degreeDeriv₂ q ∉ LinearMap.range (LieDerivation.inner ℂ (BlockWitt ℂ q) (BlockWitt ℂ q)) := by
  rintro ⟨m, hm⟩
  have hval := congrArg (fun D : LieDerivation ℂ (BlockWitt ℂ q) (BlockWitt ℂ q) ↦
    (D (BlockWitt.L ℂ q 0 1)).coeff (0, 1)) hm
  have hinner :
      ((LieDerivation.inner ℂ (BlockWitt ℂ q) (BlockWitt ℂ q) m) (BlockWitt.L ℂ q 0 1)).coeff
        (0, 1) = 0 :=
    lie_L_zero_one_coeff_zero_one q m
  rw [hinner, degreeDeriv₂_L, Int.cast_one, one_smul, BlockWitt.coeff_L,
    Finsupp.single_eq_same] at hval
  exact zero_ne_one hval

/-- Refutation of $H^1(B(q), B(q)) = 0$ for every `q : ℂ` in terms of
`TauCeti.LieModule.Cohomology.firstCohomology`. -/
theorem firstCohomology_blockWitt_nontrivial (q : ℂ) :
    Nontrivial
      (TauCeti.LieModule.Cohomology.firstCohomology ℂ (BlockWitt ℂ q) (BlockWitt ℂ q)) := by
  rw [← not_subsingleton_iff_nontrivial,
    TauCeti.LieModule.Cohomology.subsingleton_firstCohomology_iff]
  intro hall
  let ω : TauCeti.LieModule.Cohomology.oneCocycle ℂ (BlockWitt ℂ q) (BlockWitt ℂ q) :=
    ⟨(degreeDeriv₂ q : BlockWitt ℂ q →ₗ[ℂ] BlockWitt ℂ q),
      (TauCeti.LieModule.Cohomology.mem_oneCocycle_iff ℂ (BlockWitt ℂ q) (BlockWitt ℂ q)).mpr
        fun x y ↦ (degreeDeriv₂ q).apply_lie_eq_sub x y⟩
  obtain ⟨m, hm⟩ := hall ω
  apply degreeDeriv₂_not_mem_range_inner q
  refine ⟨m, LieDerivation.ext fun x ↦ ?_⟩
  have hx := LinearMap.congr_fun (congrArg Subtype.val hm) x
  simpa [ω, TauCeti.LieModule.Cohomology.d₀₁_apply] using hx

/-- Refutation of $H^1(B(q), B(q)) = 0$ for every `q : ℂ` in terms of the degree-1 homology of the
Chevalley--Eilenberg cochain complex `TauCeti.LieModule.Cohomology.cochainComplex`. -/
theorem cohomology_one_blockWitt_nontrivial (q : ℂ) :
    Nontrivial (TauCeti.LieModule.Cohomology.cohomology ℂ (BlockWitt ℂ q) (BlockWitt ℂ q) 1) := by
  let K := TauCeti.LieModule.Cohomology.cochainComplex ℂ (BlockWitt ℂ q) (BlockWitt ℂ q)
  let S := K.sc' 0 1 2
  let iso : K.homology 1 ≅ S.moduleCatLeftHomologyData.H :=
    K.homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫ S.moduleCatHomologyIso
  let ω : BlockWitt ℂ q [⋀^Fin 1]→ₗ[ℂ] BlockWitt ℂ q :=
    (TauCeti.LieModule.Cohomology.oneCochainEquiv ℂ (BlockWitt ℂ q) (BlockWitt ℂ q)).symm
      (degreeDeriv₂ q : BlockWitt ℂ q →ₗ[ℂ] BlockWitt ℂ q)
  have hω : S.g.hom ω = 0 := by
    rw [HomologicalComplex.shortComplexFunctor'_obj_g,
      TauCeti.LieModule.Cohomology.cochainComplex_d_succ]
    change TauCeti.LieModule.Cohomology.d ℂ (BlockWitt ℂ q) (BlockWitt ℂ q) 1 ω = 0
    apply (TauCeti.LieModule.Cohomology.twoCochainEquiv
      ℂ (BlockWitt ℂ q) (BlockWitt ℂ q)).injective
    rw [TauCeti.LieModule.Cohomology.twoCochainEquiv_d_one, map_zero,
      LinearEquiv.apply_symm_apply]
    ext x y
    simp [LieModule.Cohomology.d₁₂_apply_apply]
  let c : LinearMap.ker S.g.hom := ⟨ω, LinearMap.mem_ker.mpr hω⟩
  let c₀ : LinearMap.ker S.g.hom := 0
  have hne : S.moduleCatLeftHomologyData.π.hom c ≠
      S.moduleCatLeftHomologyData.π.hom c₀ := by
    rw [ne_eq, CategoryTheory.ShortComplex.moduleCatLeftHomologyData_π_hom_eq_iff]
    rintro ⟨y, hy⟩
    let y₀ : BlockWitt ℂ q [⋀^Fin 0]→ₗ[ℂ] BlockWitt ℂ q := y
    rw [HomologicalComplex.shortComplexFunctor'_obj_f,
      TauCeti.LieModule.Cohomology.cochainComplex_d_succ] at hy
    change TauCeti.LieModule.Cohomology.d ℂ (BlockWitt ℂ q) (BlockWitt ℂ q) 0 y₀ = ω - 0 at hy
    rw [sub_zero] at hy
    have hy' := congrArg
      (TauCeti.LieModule.Cohomology.oneCochainEquiv ℂ (BlockWitt ℂ q) (BlockWitt ℂ q)) hy
    have hy_eq := TauCeti.LieModule.Cohomology.oneCochainEquiv_d_zero
      (R := ℂ) (L := BlockWitt ℂ q) (M := BlockWitt ℂ q) y₀
    rw [hy_eq, LinearEquiv.apply_symm_apply] at hy'
    apply degreeDeriv₂_not_mem_range_inner q
    refine ⟨y₀ ![], LieDerivation.ext fun x ↦ ?_⟩
    simpa [TauCeti.LieModule.Cohomology.d₀₁_apply] using LinearMap.congr_fun hy' x
  refine ⟨⟨iso.inv (S.moduleCatLeftHomologyData.π.hom c),
    iso.inv (S.moduleCatLeftHomologyData.π.hom c₀), fun heq ↦ hne ?_⟩⟩
  have heq' := congrArg iso.hom heq
  simpa using heq'

/-- Literal negation of $H^1(B(q), B(q)) = 0$ for every `q : ℂ` on
`TauCeti.LieModule.Cohomology.firstCohomology`. -/
theorem not_subsingleton_firstCohomology_blockWitt (q : ℂ) :
    ¬ Subsingleton
      (TauCeti.LieModule.Cohomology.firstCohomology ℂ (BlockWitt ℂ q) (BlockWitt ℂ q)) :=
  not_subsingleton_iff_nontrivial.mpr (firstCohomology_blockWitt_nontrivial q)

/-- Literal negation of $H^1(B(q), B(q)) = 0$ for every `q : ℂ` on
`TauCeti.LieModule.Cohomology.cohomology ℂ (BlockWitt ℂ q) (BlockWitt ℂ q) 1`. -/
theorem not_subsingleton_cohomology_one_blockWitt (q : ℂ) :
    ¬ Subsingleton
      (TauCeti.LieModule.Cohomology.cohomology ℂ (BlockWitt ℂ q) (BlockWitt ℂ q) 1) :=
  not_subsingleton_iff_nontrivial.mpr (cohomology_one_blockWitt_nontrivial q)

end FirstCohomology

end

end Papers.arxiv_2512_12093
