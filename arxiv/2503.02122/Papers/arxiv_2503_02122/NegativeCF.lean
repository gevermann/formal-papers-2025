module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.RationalQuantization
public import PaperLib.LowDimTopology.Plumbing.HirzebruchJung

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Negative Continued Fractions on $\mathbb{Q}$ and Quantized Transfer Matrices

Develops negative (Hirzebruch–Jung) continued fraction expansions over all of $\mathbb{Q}$, the
classical and quantized transfer matrices $M(c_1, \dots, c_k)$ and $M_q(c_1, \dots, c_k)$,
representation of every determinant-$-1$ element of $\mathrm{PGL}_2(\mathbb{Z})$ as
$N M(c_1, \dots, c_k)$, and uniqueness of $\mathrm{GL}_2(\Lambda)$ lifts with determinant
$\pm q^m t$ up to signed powers $\pm q^r$ under standard Lean axioms.

## Main declarations

* `IsNegCF`, `negCFExpand`, `negCFExpand_isNegCF`, `hjFraction_negCFExpand`,
  `existsUnique_hjFraction_of_isNegCF`.
* `hjMatrixSL`, `hjMatrixGL`, `hjPGL`, `hjPGL_smul_infty`, `pglDet_hjPGL`, `hjReflNegMat`.
* `hjQNqMat`, `hjQStep`, `hjQMatrix`, `hjQExpSum`, `hjQMatrixGL`, `det_hjQMatrix`, `det_hjQNqMat`,
  `det_hjQMatrixGL`.
* `map_laurentToLambda_hjQNqMat`, `map_laurentToLambda_hjQStep`, `map_laurentToLambda_hjQMatrix`,
  `map_laurentToLambda_hjQNqMat_mul_hjQMatrix`, `map_evalOneLaurent_hjQStep`,
  `map_evalOneLaurent_hjQMatrix`, `map_evalOneLaurent_hjQNqMat`.
* `exists_toPGL_eq_hjPGL`, `exists_eq_pglN_mul_hjPGL`, `eq_qUnit_scalar_of_mk_eq`,
  `eq_qUnit_scalar_of_mk_eq_pgl2qHom`.

## Source correspondence

* Section 2.3 (lines 818–840: negative continued fractions on $\mathbb{Q}$ and transfer matrices
  $M(c_1, \dots, c_k)$, $M_q(c_1, \dots, c_k)$) of `arXiv:2503.02122v2`
  (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open LaurentPolynomial OnePoint
open scoped Matrix MatrixGroups OnePoint

/-! ### 1. Negative Continued Fractions on $\mathbb{Q}$ -/

/-- A nonempty integer list `cs = c₁ :: rest` is an admissible negative (Hirzebruch–Jung)
continued fraction on `ℚ` if `c₁ ∈ ℤ` and every entry of `rest` is at least `2`. -/
def IsNegCF (cs : List ℤ) : Prop :=
  cs ≠ [] ∧ ∀ c ∈ cs.tail, 2 ≤ c

theorem isNegCF_def (cs : List ℤ) : IsNegCF cs ↔ cs ≠ [] ∧ ∀ c ∈ cs.tail, 2 ≤ c := Iff.rfl

theorem isNegCF_singleton (c₁ : ℤ) : IsNegCF [c₁] := ⟨List.cons_ne_nil c₁ [], by simp⟩

@[simp]
theorem isNegCF_cons_iff {c₁ : ℤ} {rest : List ℤ} :
    IsNegCF (c₁ :: rest) ↔ ∀ c ∈ rest, 2 ≤ c := by
  simp [IsNegCF]

/-- Canonical negative continued fraction expansion `⟦c₁, c₂, …, cₖ⟧` of an arbitrary rational
number `x : ℚ`, writing `x = ⌈x⌉ - r` with `0 ≤ r < 1` and expanding `r⁻¹ > 1` via
`TauCeti.hjExpand` when `r ≠ 0`. -/
def negCFExpand (x : ℚ) : List ℤ :=
  let c₁ : ℤ := ⌈x⌉
  let r : ℚ := (c₁ : ℚ) - x
  if r = 0 then [c₁]
  else c₁ :: TauCeti.hjExpand r⁻¹.num.natAbs r⁻¹.den

theorem negCFExpand_def (x : ℚ) :
    negCFExpand x =
      let c₁ : ℤ := ⌈x⌉
      let r : ℚ := (c₁ : ℚ) - x
      if r = 0 then [c₁]
      else c₁ :: TauCeti.hjExpand r⁻¹.num.natAbs r⁻¹.den := by rfl

@[simp]
theorem negCFExpand_intCast (n : ℤ) : negCFExpand (n : ℚ) = [n] := by
  simp [negCFExpand]

private lemma inv_ceil_sub_bounds {x : ℚ} (hne : ((⌈x⌉ : ℤ) : ℚ) - x ≠ 0) :
    let r : ℚ := (⌈x⌉ : ℤ) - x
    0 < r⁻¹.den ∧ r⁻¹.den < r⁻¹.num.natAbs ∧
      Nat.Coprime r⁻¹.num.natAbs r⁻¹.den ∧
      (r⁻¹.num.natAbs : ℚ) / (r⁻¹.den : ℚ) = r⁻¹ := by
  intro r
  have hr_pos : 0 < r := lt_of_le_of_ne (sub_nonneg.mpr (Int.le_ceil x)) hne.symm
  have hr_lt_one : r < 1 := by
    have hlt : (⌈x⌉ : ℚ) < x + 1 := Int.ceil_lt_add_one x
    dsimp [r]; linarith
  have hinv_gt_one : 1 < r⁻¹ := (one_lt_inv₀ hr_pos).mpr hr_lt_one
  have hnum_pos : 0 < r⁻¹.num := Rat.num_pos.mpr (lt_trans zero_lt_one hinv_gt_one)
  have hden_pos : 0 < r⁻¹.den := r⁻¹.den_pos
  have habs_int : ((r⁻¹.num.natAbs : ℕ) : ℤ) = r⁻¹.num := Int.natAbs_of_nonneg hnum_pos.le
  have habs_cast : (r⁻¹.num.natAbs : ℚ) = (r⁻¹.num : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) habs_int
  have hdiv : (r⁻¹.num.natAbs : ℚ) / (r⁻¹.den : ℚ) = r⁻¹ := by
    rw [habs_cast, Rat.num_div_den]
  have hlt_nat : r⁻¹.den < r⁻¹.num.natAbs := by
    have hlt_q : (r⁻¹.den : ℚ) < (r⁻¹.num.natAbs : ℚ) :=
      (one_lt_div (by exact_mod_cast hden_pos)).mp (hdiv.symm ▸ hinv_gt_one)
    exact_mod_cast hlt_q
  exact ⟨hden_pos, hlt_nat, r⁻¹.reduced, hdiv⟩

theorem negCFExpand_isNegCF (x : ℚ) : IsNegCF (negCFExpand x) := by
  rw [negCFExpand_def]
  dsimp only
  split_ifs with hr
  · exact isNegCF_singleton _
  · rw [isNegCF_cons_iff]
    obtain ⟨hq, hqp, hcop, _⟩ := inv_ceil_sub_bounds hr
    exact fun _ hc ↦ TauCeti.two_le_of_mem_hjExpand hq hqp hcop hc

@[simp]
theorem hjFraction_negCFExpand (x : ℚ) : TauCeti.hjFraction (negCFExpand x) = x := by
  rw [negCFExpand_def]
  dsimp only
  split_ifs with hr
  · rw [TauCeti.hjFraction_singleton]
    linarith
  · obtain ⟨hq, hqp, hcop, hdiv⟩ := inv_ceil_sub_bounds hr
    obtain ⟨b, s, hbs⟩ := List.exists_cons_of_ne_nil (TauCeti.hjExpand_ne_nil hq hqp hcop)
    have hrest2 : ∀ c ∈ b :: s, 2 ≤ c := by
      rw [← hbs]; exact fun _ hc ↦ TauCeti.two_le_of_mem_hjExpand hq hqp hcop hc
    have hfrac : TauCeti.hjFraction (b :: s) = ((⌈x⌉ : ℤ) - x)⁻¹ := by
      rw [← hbs, TauCeti.hjFraction_hjExpand hq hqp hcop, hdiv]
    rw [hbs, TauCeti.hjFraction_cons_cons _ b s hrest2, hfrac, inv_inv]
    ring

/-- Existence and uniqueness of the negative continued fraction expansion `x = ⟦c₁, …, cₖ⟧` on
all of `ℚ` (`c₁ ∈ ℤ`, `cᵢ ≥ 2` for `i ≥ 2`). -/
theorem existsUnique_hjFraction_of_isNegCF (x : ℚ) :
    ∃! cs : List ℤ, IsNegCF cs ∧ TauCeti.hjFraction cs = x := by
  refine ⟨negCFExpand x, ⟨negCFExpand_isNegCF x, hjFraction_negCFExpand x⟩, ?_⟩
  rintro cs ⟨⟨hne, htail⟩, rfl⟩
  obtain ⟨c₁, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.tail_cons] at htail
  cases rest with
  | nil => simp
  | cons c₂ s =>
    set x₀ : ℚ := TauCeti.hjFraction (c₁ :: c₂ :: s)
    have hgt1 : 1 < TauCeti.hjFraction (c₂ :: s) := TauCeti.one_lt_hjFraction htail
    have hpos : 0 < TauCeti.hjFraction (c₂ :: s) := lt_trans zero_lt_one hgt1
    have hinv_pos : 0 < (TauCeti.hjFraction (c₂ :: s))⁻¹ := inv_pos.mpr hpos
    have hinv_lt : (TauCeti.hjFraction (c₂ :: s))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
    have hval : x₀ = (c₁ : ℚ) - (TauCeti.hjFraction (c₂ :: s))⁻¹ :=
      TauCeti.hjFraction_cons_cons c₁ c₂ s htail
    have hceil : ⌈x₀⌉ = c₁ := by
      rw [Int.ceil_eq_iff, hval]
      exact ⟨by linarith, by linarith⟩
    have hr_eq : ((⌈x₀⌉ : ℤ) : ℚ) - x₀ = (TauCeti.hjFraction (c₂ :: s))⁻¹ := by
      rw [hceil, hval]; ring
    have hr_ne : ((⌈x₀⌉ : ℤ) : ℚ) - x₀ ≠ 0 := hr_eq ▸ hinv_pos.ne'
    obtain ⟨hq, hqp, hcop, hdiv⟩ := inv_ceil_sub_bounds hr_ne
    have htail_eq : c₂ :: s =
        TauCeti.hjExpand (((⌈x₀⌉ : ℤ) - x₀)⁻¹).num.natAbs (((⌈x₀⌉ : ℤ) - x₀)⁻¹).den := by
      refine TauCeti.hjFraction_injOn ⟨List.cons_ne_nil _ _, htail⟩
        ⟨TauCeti.hjExpand_ne_nil hq hqp hcop,
          fun _ hc ↦ TauCeti.two_le_of_mem_hjExpand hq hqp hcop hc⟩ ?_
      rw [TauCeti.hjFraction_hjExpand hq hqp hcop, hdiv, hr_eq, inv_inv]
    rw [negCFExpand_def, ite_eq_right hr_ne, ← htail_eq, hceil]

/-! ### 2. Classical and Quantized Hirzebruch–Jung Transfer Matrices -/

/-- Classical Hirzebruch–Jung transfer matrix `M(cs)` lifted to `SL(2, ℤ)`. -/
def hjMatrixSL (cs : List ℤ) : SL(2, ℤ) :=
  ⟨TauCeti.hjMatrix cs, TauCeti.det_hjMatrix cs⟩

theorem hjMatrixSL_def (cs : List ℤ) :
    hjMatrixSL cs = ⟨TauCeti.hjMatrix cs, TauCeti.det_hjMatrix cs⟩ := by rfl

@[simp, grind =]
theorem coe_hjMatrixSL (cs : List ℤ) :
    (hjMatrixSL cs : Matrix (Fin 2) (Fin 2) ℤ) = TauCeti.hjMatrix cs := by rfl

/-- Classical Hirzebruch–Jung transfer matrix `M(cs)` lifted to `GL (Fin 2) ℤ`. -/
def hjMatrixGL (cs : List ℤ) : GL (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.toGL (hjMatrixSL cs)

theorem hjMatrixGL_def (cs : List ℤ) :
    hjMatrixGL cs = Matrix.SpecialLinearGroup.toGL (hjMatrixSL cs) := by rfl

@[simp, grind =]
theorem coe_hjMatrixGL (cs : List ℤ) :
    (hjMatrixGL cs : Matrix (Fin 2) (Fin 2) ℤ) = TauCeti.hjMatrix cs := by rfl

@[simp, grind =]
theorem det_hjMatrixGL (cs : List ℤ) : (hjMatrixGL cs).det = 1 := by
  ext; simp [hjMatrixGL]

/-- Projective Hirzebruch–Jung element `M(cs) = R^{c₁} S ⋯ R^{cₖ} S` in `PGL(2, ℤ)`. -/
def hjPGL (cs : List ℤ) : PGL(2, ℤ) :=
  Matrix.ProjGenLinGroup.mk (hjMatrixGL cs)

theorem hjPGL_def (cs : List ℤ) : hjPGL cs = Matrix.ProjGenLinGroup.mk (hjMatrixGL cs) := by rfl

@[simp]
theorem hjPGL_nil : hjPGL [] = 1 := by
  have h1 : hjMatrixGL [] = 1 := by ext i j; simp
  rw [hjPGL_def, h1, map_one]

theorem hjMatrixSL_mul (cs₁ cs₂ : List ℤ) :
    hjMatrixSL (cs₁ ++ cs₂) = hjMatrixSL cs₁ * hjMatrixSL cs₂ := by
  ext i j; simp [TauCeti.hjMatrix_append]

theorem hjMatrixGL_append (cs₁ cs₂ : List ℤ) :
    hjMatrixGL (cs₁ ++ cs₂) = hjMatrixGL cs₁ * hjMatrixGL cs₂ := by
  rw [hjMatrixGL_def, hjMatrixSL_mul, map_mul, ← hjMatrixGL_def, ← hjMatrixGL_def]

theorem hjPGL_append (cs₁ cs₂ : List ℤ) :
    hjPGL (cs₁ ++ cs₂) = hjPGL cs₁ * hjPGL cs₂ := by
  rw [hjPGL_def, hjMatrixGL_append, map_mul, ← hjPGL_def, ← hjPGL_def]

theorem hjPGL_singleton (c : ℤ) :
    hjPGL [c] = ModularGroup.pglT ^ c * ModularGroup.pglS := by
  rw [hjPGL_def, hjMatrixGL_def, ← Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
    ModularGroup.pglT_def, ModularGroup.pglS_def, ← map_zpow, ← map_mul]
  congr 1
  rw [← QuotientGroup.mk_zpow, ← QuotientGroup.mk_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.hjMatrix_singleton, Matrix.mul_apply, Fin.sum_univ_two,
      ModularGroup.coe_T_zpow, ModularGroup.coe_S]

theorem hjPGL_cons (c : ℤ) (cs : List ℤ) :
    hjPGL (c :: cs) = ModularGroup.pglT ^ c * ModularGroup.pglS * hjPGL cs := by
  rw [← List.singleton_append, hjPGL_append, hjPGL_singleton]

theorem hjPGL_eq_toPGL (cs : List ℤ) :
    hjPGL cs = Matrix.ProjectiveSpecialLinearGroup.toPGL (hjMatrixSL cs : PSL(2, ℤ)) := by
  rw [hjPGL_def, hjMatrixGL_def, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk]

@[simp]
theorem pglDet_hjPGL (cs : List ℤ) : ModularGroup.pglDet (hjPGL cs) = 1 := by
  rw [hjPGL_def, ModularGroup.pglDet_mk, det_hjMatrixGL]

theorem mk_reflNegGL_mul_hjMatrixGL (cs : List ℤ) :
    Matrix.ProjGenLinGroup.mk (ModularGroup.reflNegGL * hjMatrixGL cs) =
      ModularGroup.pglN * hjPGL cs := by
  rw [map_mul, ModularGroup.mk_reflNegGL, hjPGL_def]

/-- Reflection matrix `N = [[-1, 0], [0, 1]]` over `ℤ`. -/
def hjReflNegMat : Matrix (Fin 2) (Fin 2) ℤ :=
  (ModularGroup.reflNegGL : Matrix (Fin 2) (Fin 2) ℤ)

theorem hjReflNegMat_def :
    hjReflNegMat = (ModularGroup.reflNegGL : Matrix (Fin 2) (Fin 2) ℤ) := by rfl

@[simp, grind =]
theorem hjReflNegMat_apply (i j : Fin 2) :
    hjReflNegMat i j = match i, j with | 0, 0 => -1 | 1, 1 => 1 | _, _ => 0 :=
  ModularGroup.reflNegGL_apply i j

@[simp]
theorem hjReflNegMat_sq : hjReflNegMat * hjReflNegMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Quantized reflection matrix `N_q = [[-1, 1 - q⁻¹], [q - 1, 1]]` over `ℤ[T;T⁻¹]`. -/
noncomputable def hjQNqMat : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1
    | 0, 1 => 1 - T (-1)
    | 1, 0 => T 1 - 1
    | 1, 1 => 1

theorem hjQNqMat_def :
    hjQNqMat = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -1
      | 0, 1 => 1 - T (-1)
      | 1, 0 => T 1 - 1
      | 1, 1 => 1 := by rfl

@[simp, grind =]
theorem hjQNqMat_apply (i j : Fin 2) :
    hjQNqMat i j = match i, j with
      | 0, 0 => -1
      | 0, 1 => 1 - T (-1)
      | 1, 0 => T 1 - 1
      | 1, 1 => 1 := by rfl

/-- Quantized Hirzebruch–Jung step matrix `M_q(c) = R_q^c S_q = [[[c]_q^♯, -q^{c-1}], [1, 0]]`
over `ℤ[T;T⁻¹]`. -/
noncomputable def hjQStep (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => qIntLaurent c
    | 0, 1 => -T (c - 1)
    | 1, 0 => 1
    | 1, 1 => 0

theorem hjQStep_def (c : ℤ) :
    hjQStep c = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => qIntLaurent c
      | 0, 1 => -T (c - 1)
      | 1, 0 => 1
      | 1, 1 => 0 := by rfl

@[simp, grind =]
theorem hjQStep_apply (c : ℤ) (i j : Fin 2) :
    hjQStep c i j = match i, j with
      | 0, 0 => qIntLaurent c
      | 0, 1 => -T (c - 1)
      | 1, 0 => 1
      | 1, 1 => 0 := by rfl

@[simp]
theorem det_hjQStep (c : ℤ) : (hjQStep c).det = T (c - 1) := by
  rw [Matrix.det_fin_two]; simp

/-- Quantized Hirzebruch–Jung transfer matrix `M_q(c₁, …, cₖ) = ∏ M_q(cᵢ)` over `ℤ[T;T⁻¹]`. -/
noncomputable def hjQMatrix (cs : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
  (cs.map hjQStep).prod

theorem hjQMatrix_def (cs : List ℤ) : hjQMatrix cs = (cs.map hjQStep).prod := by rfl

@[simp, grind =] theorem hjQMatrix_nil : hjQMatrix [] = 1 := by rfl

theorem hjQMatrix_singleton (c : ℤ) : hjQMatrix [c] = hjQStep c := by simp [hjQMatrix]

theorem hjQMatrix_cons (c : ℤ) (cs : List ℤ) :
    hjQMatrix (c :: cs) = hjQStep c * hjQMatrix cs := by simp [hjQMatrix]

theorem hjQMatrix_append (cs₁ cs₂ : List ℤ) :
    hjQMatrix (cs₁ ++ cs₂) = hjQMatrix cs₁ * hjQMatrix cs₂ := by
  simp [hjQMatrix, List.prod_append]

/-- Exponent sum `∑ (cᵢ - 1)` governing the determinant and palindromicity degree of `M_q(cs)`. -/
def hjQExpSum (cs : List ℤ) : ℤ :=
  (cs.map fun c ↦ c - 1).sum

theorem hjQExpSum_def (cs : List ℤ) : hjQExpSum cs = (cs.map fun c ↦ c - 1).sum := by rfl

@[simp, grind =] theorem hjQExpSum_nil : hjQExpSum [] = 0 := by rfl
@[simp, grind =] theorem hjQExpSum_cons (c : ℤ) (cs : List ℤ) :
    hjQExpSum (c :: cs) = (c - 1) + hjQExpSum cs := by simp [hjQExpSum]
@[simp] theorem hjQExpSum_append (cs₁ cs₂ : List ℤ) :
    hjQExpSum (cs₁ ++ cs₂) = hjQExpSum cs₁ + hjQExpSum cs₂ := by simp [hjQExpSum]
@[simp] theorem hjQExpSum_reverse (cs : List ℤ) :
    hjQExpSum cs.reverse = hjQExpSum cs := by simp [hjQExpSum]

@[simp]
theorem det_hjQMatrix (cs : List ℤ) : (hjQMatrix cs).det = T (hjQExpSum cs) := by
  induction cs with
  | nil => simp [T_zero]
  | cons c rest ih =>
    rw [hjQMatrix_cons, Matrix.det_mul, det_hjQStep, ih, ← T_add, hjQExpSum_cons]

@[simp]
theorem det_hjQNqMat : hjQNqMat.det = -T (-1) * tLaurent := by
  have h1 : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
  have h1' : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  have h2 : (T (-1) : ℤ[T;T⁻¹]) * T 2 = T 1 := by rw [← T_add]; norm_num
  rw [Matrix.det_fin_two, tLaurent_def]
  simp only [Fin.isValue, hjQNqMat_apply]
  linear_combination h1' + h2 - h1

/-- `GL (Fin 2) LambdaRing` counterpart `M_q(cs) = (cs.map (c ↦ R_q^c S_q)).prod`. -/
noncomputable def hjQMatrixGL (cs : List ℤ) : GL (Fin 2) LambdaRing :=
  (cs.map fun c ↦ matRq ^ c * matSq).prod

theorem hjQMatrixGL_def (cs : List ℤ) :
    hjQMatrixGL cs = (cs.map fun c ↦ matRq ^ c * matSq).prod := by rfl

@[simp] theorem hjQMatrixGL_nil : hjQMatrixGL [] = 1 := by rfl

theorem hjQMatrixGL_cons (c : ℤ) (cs : List ℤ) :
    hjQMatrixGL (c :: cs) = (matRq ^ c * matSq) * hjQMatrixGL cs := by simp [hjQMatrixGL]

theorem hjQMatrixGL_append (cs₁ cs₂ : List ℤ) :
    hjQMatrixGL (cs₁ ++ cs₂) = hjQMatrixGL cs₁ * hjQMatrixGL cs₂ := by
  simp [hjQMatrixGL, List.prod_append]

theorem map_laurentToLambda_hjQNqMat :
    hjQNqMat.map laurentToLambda = (matNq : Matrix (Fin 2) (Fin 2) LambdaRing) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.map_apply, hjQNqMat_apply,
      matNq_apply, map_neg, map_one, map_sub, val_qUnit_inv, qElem_def]

theorem map_laurentToLambda_hjQStep (c : ℤ) :
    (hjQStep c).map laurentToLambda =
      ((matRq ^ c * matSq : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.map_apply, hjQStep_apply,
      laurentToLambda_qIntLaurent, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, matRq_zpow,
      matSq_apply, mul_zero, mul_one, zero_add]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.map_apply, hjQStep_apply, map_neg,
      laurentToLambda_T, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, matRq_zpow,
      matSq_apply, mul_neg, mul_zero, add_zero, sub_eq_add_neg, zpow_add, zpow_neg_one]
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.map_apply, hjQStep_apply, map_one,
      Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, matRq_zpow, matSq_apply, mul_zero,
      mul_one, zero_add]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.map_apply, hjQStep_apply, map_zero,
      Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, matRq_zpow, matSq_apply, zero_mul,
      mul_zero, add_zero]

theorem map_laurentToLambda_hjQMatrix (cs : List ℤ) :
    (hjQMatrix cs).map laurentToLambda =
      (hjQMatrixGL cs : Matrix (Fin 2) (Fin 2) LambdaRing) := by
  induction cs with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp
  | cons c rest ih =>
    rw [hjQMatrix_cons, hjQMatrixGL_cons, Units.val_mul, ← ih, ← map_laurentToLambda_hjQStep,
      Matrix.map_mul]

theorem map_laurentToLambda_hjQNqMat_mul_hjQMatrix (cs : List ℤ) :
    (hjQNqMat * hjQMatrix cs).map laurentToLambda =
      ((matNq * hjQMatrixGL cs : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) := by
  rw [Matrix.map_mul, map_laurentToLambda_hjQNqMat, map_laurentToLambda_hjQMatrix, Units.val_mul]

@[simp]
theorem det_hjQMatrixGL (cs : List ℤ) :
    (hjQMatrixGL cs).det = qUnit ^ hjQExpSum cs := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    rw [hjQMatrixGL_cons, map_mul, map_mul, map_zpow, det_matRq, det_matSq, ih, hjQExpSum_cons,
      zpow_add, zpow_sub_one]

@[simp]
theorem map_evalOneLaurent_hjQStep (c : ℤ) :
    (hjQStep c).map evalOneLaurent = TauCeti.hjStepMatrix c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hjQStep]

@[simp]
theorem map_evalOneLaurent_hjQMatrix (cs : List ℤ) :
    (hjQMatrix cs).map evalOneLaurent = TauCeti.hjMatrix cs := by
  induction cs with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp
  | cons c rest ih =>
    rw [hjQMatrix_cons, Matrix.map_mul, map_evalOneLaurent_hjQStep, ih, TauCeti.hjMatrix_cons]

@[simp]
theorem map_evalOneLaurent_hjQNqMat :
    hjQNqMat.map evalOneLaurent = hjReflNegMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hjQNqMat, hjReflNegMat]

@[simp]
theorem mk_hjQMatrixGL (cs : List ℤ) :
    Matrix.ProjGenLinGroup.mk (hjQMatrixGL cs) = pgl2qHom (hjPGL cs) := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    rw [hjQMatrixGL_cons, map_mul, map_mul, map_zpow, ih, hjPGL_cons, map_mul, map_mul, map_zpow,
      pgl2qHom_pglT, pgl2qHom_pglS, pglRq_def, pglSq_def]

@[simp]
theorem mk_matNq_mul_hjQMatrixGL (cs : List ℤ) :
    Matrix.ProjGenLinGroup.mk (matNq * hjQMatrixGL cs) =
      pgl2qHom (ModularGroup.pglN * hjPGL cs) := by
  rw [map_mul, mk_hjQMatrixGL, map_mul, pgl2qHom_pglN, pglNq_def]

/-! ### 3. Word Decompositions in $\mathrm{PGL}_2(\mathbb{Z})$ and Lift Uniqueness -/

theorem hjPGL_smul_infty (cs : List ℤ) (hcs : IsNegCF cs) :
    ModularGroup.pgl2zToPGL2 ℚ (hjPGL cs) • (∞ : OnePoint ℚ) =
      (TauCeti.hjFraction cs : OnePoint ℚ) := by
  obtain ⟨c₁, rest, rfl⟩ := List.exists_cons_of_ne_nil hcs.1
  have hrest : ∀ c ∈ rest, 2 ≤ c := (isNegCF_cons_iff.mp hcs)
  rw [hjPGL_eq_toPGL, ModularGroup.pgl2zToPGL2_toPGL_smul, ModularGroup.psl2zToPSL2_mk,
    Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff]
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    coe_hjMatrixSL, Int.coe_castRingHom, ne_eq, Int.cast_eq_zero,
    TauCeti.hjMatrix_zero_zero, TauCeti.hjMatrix_cons_one_zero, TauCeti.hjFraction_def,
    List.tail_cons]
  have hne : (TauCeti.minusContinuant rest : ℚ) ≠ 0 := by
    exact_mod_cast (TauCeti.minusContinuant_pos hrest).ne'
  exact ⟨(TauCeti.minusContinuant_pos hrest).ne', (div_mul_cancel₀ _ hne).symm⟩

private lemma pglT_zpow_eq_hjPGL (r : ℤ) :
    ∃ ts : List ℤ, ModularGroup.pglT ^ r = hjPGL ts := by
  refine ⟨[r + 1, 1, 1], ?_⟩
  have hmat : hjMatrixSL [r + 1, 1, 1] = -ModularGroup.T ^ r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hjMatrixSL, TauCeti.hjMatrix_cons, TauCeti.hjMatrix_nil,
        Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
  rw [hjPGL_eq_toPGL, ModularGroup.pglT_def, ← map_zpow, ← QuotientGroup.mk_zpow, hmat]
  congr 1
  rw [QuotientGroup.eq, Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  exact Or.inr (by simp)

/-- Every element `γ : PSL(2, ℤ)` is represented in `PGL(2, ℤ)` by `hjPGL cs` for some integer
list `cs`. -/
theorem exists_toPGL_eq_hjPGL (γ : PSL(2, ℤ)) :
    ∃ cs : List ℤ, Matrix.ProjectiveSpecialLinearGroup.toPGL γ = hjPGL cs := by
  cases hinf : ModularGroup.psl2zToPSL2 ℚ γ • (∞ : OnePoint ℚ) using OnePoint.rec with
  | infty =>
    obtain ⟨r, rfl⟩ := (ModularGroup.mem_stabilizer_psl2z_infty_iff γ).mp hinf
    rw [map_zpow, ← ModularGroup.pglT_def]
    exact pglT_zpow_eq_hjPGL r
  | coe x =>
    have hsmul : ModularGroup.pgl2zToPGL2 ℚ (hjPGL (negCFExpand x)) • (∞ : OnePoint ℚ) =
        (x : OnePoint ℚ) := by
      simpa using hjPGL_smul_infty (negCFExpand x) (negCFExpand_isNegCF x)
    rw [hjPGL_eq_toPGL, ModularGroup.pgl2zToPGL2_toPGL_smul] at hsmul
    have hstab : ModularGroup.psl2zToPSL2 ℚ ((hjMatrixSL (negCFExpand x) : PSL(2, ℤ))⁻¹ * γ) •
        (∞ : OnePoint ℚ) = ∞ := by
      rw [map_mul, map_inv, mul_smul, hinf, ← hsmul, inv_smul_smul]
    obtain ⟨r, hr⟩ := (ModularGroup.mem_stabilizer_psl2z_infty_iff _).mp hstab
    obtain ⟨ts, hts⟩ := pglT_zpow_eq_hjPGL r
    refine ⟨negCFExpand x ++ ts, ?_⟩
    have hγ : γ =
        (hjMatrixSL (negCFExpand x) : PSL(2, ℤ)) * (ModularGroup.T : PSL(2, ℤ)) ^ r := by
      rw [← hr, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [hγ, map_mul, map_zpow, ← ModularGroup.pglT_def, hts, ← hjPGL_eq_toPGL, hjPGL_append]

/-- Every `M : PGL(2, ℤ)` with `ModularGroup.pglDet M = -1` decomposes as
`ModularGroup.pglN * hjPGL cs` for some `cs : List ℤ`. -/
theorem exists_eq_pglN_mul_hjPGL {M : PGL(2, ℤ)} (hM : ModularGroup.pglDet M = -1) :
    ∃ cs : List ℤ, M = ModularGroup.pglN * hjPGL cs := by
  have hker : ModularGroup.pglN * M ∈ ModularGroup.pglDet.ker := by
    rw [MonoidHom.mem_ker, map_mul, ModularGroup.pglDet_pglN, hM]; simp
  rw [← ModularGroup.toPGL_range_eq_ker_pglDet] at hker
  obtain ⟨γ, hγ⟩ := hker
  obtain ⟨cs, hcs⟩ := exists_toPGL_eq_hjPGL γ
  refine ⟨cs, ?_⟩
  calc M = ModularGroup.pglN * (ModularGroup.pglN * M) := by
        rw [← mul_assoc, ← sq, ModularGroup.pglN_sq, one_mul]
    _ = ModularGroup.pglN * hjPGL cs := by rw [← hγ, hcs]

private lemma not_tLaurent_pow_succ_mul_unit_eq_one (k : ℕ) (w : ℤ[T;T⁻¹])
    (h : tLaurent ^ (k + 1) * w = 1) : False :=
  tLaurent_prime.not_isUnit <| isUnit_iff_exists_inv.mpr ⟨tLaurent ^ k * w, by
    rw [← mul_assoc, ← pow_succ', h]⟩

/-- Any two `GL (Fin 2) LambdaRing` lifts `G₁, G₂` of the same projective class whose determinants
have `tUnit`-exponent `1` (`det ∈ {± q^m t}`) differ only by a signed power `± q^r`. -/
theorem eq_qUnit_scalar_of_mk_eq {G₁ G₂ : GL (Fin 2) LambdaRing}
    (hmk : Matrix.ProjGenLinGroup.mk G₁ = Matrix.ProjGenLinGroup.mk G₂)
    {m₁ m₂ : ℤ} {s₁ s₂ : LambdaRingˣ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hd₁ : G₁.det = s₁ * qUnit ^ m₁ * tUnit)
    (hd₂ : G₂.det = s₂ * qUnit ^ m₂ * tUnit) :
    ∃ r : ℤ, G₁ = Matrix.GeneralLinearGroup.scalar (Fin 2) (qUnit ^ r) * G₂ ∨
      G₁ = Matrix.GeneralLinearGroup.scalar (Fin 2) (-qUnit ^ r) * G₂ := by
  obtain ⟨u, hu_eq⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk.symm
  have hsc_comm : G₂ * Matrix.GeneralLinearGroup.scalar (Fin 2) u =
      Matrix.GeneralLinearGroup.scalar (Fin 2) u * G₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hsc_det : (Matrix.GeneralLinearGroup.scalar (Fin 2) u).det = u ^ 2 := by
    ext
    simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.det_fin_two, Matrix.scalar_apply, Units.val_pow_eq_pow_val]
    simp [sq]
  have hdet_u : (u ^ 2 : LambdaRingˣ) * G₂.det = G₁.det := by
    rw [← hu_eq, hsc_comm, map_mul, hsc_det]
  obtain ⟨r, n, hu⟩ := isUnit_lambda_iff.mp u.isUnit
  have hu_sq : (u ^ 2 : LambdaRingˣ) = qUnit ^ (2 * r) * tUnit ^ (2 * n) := by
    ext
    have h2 : ∀ (x : LambdaRingˣ) (a : ℤ),
        ((x ^ a : LambdaRingˣ) : LambdaRing) ^ 2 = ((x ^ (2 * a) : LambdaRingˣ) : LambdaRing) :=
      fun x a ↦ by rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm]; rfl
    rcases hu with huv | huv
    · rw [Units.val_pow_eq_pow_val, huv, Units.val_mul, mul_pow, h2 qUnit r, h2 tUnit n,
        Units.val_mul]
    · rw [Units.val_pow_eq_pow_val, huv, neg_sq, Units.val_mul, mul_pow, h2 qUnit r, h2 tUnit n,
        Units.val_mul]
  rw [hd₁, hd₂, hu_sq] at hdet_u
  have hn0 : n = 0 := by
    have h1 : (qUnit ^ (2 * r) * tUnit ^ (2 * n)) * (s₂ * qUnit ^ m₂) = s₁ * qUnit ^ m₁ :=
      mul_right_cancel (by simpa only [mul_assoc] using hdet_u)
    have hq_eq : (tUnit ^ (2 * n) : LambdaRingˣ) = s₁ * s₂⁻¹ * qUnit ^ (m₁ - m₂ - 2 * r) := by
      calc tUnit ^ (2 * n)
          = (qUnit ^ (2 * r))⁻¹ *
              ((qUnit ^ (2 * r) * tUnit ^ (2 * n)) * (s₂ * qUnit ^ m₂)) *
              (s₂ * qUnit ^ m₂)⁻¹ := by group
        _ = (qUnit ^ (2 * r))⁻¹ * (s₁ * qUnit ^ m₁) * (s₂ * qUnit ^ m₂)⁻¹ := by rw [h1]
        _ = s₁ * s₂⁻¹ * qUnit ^ (m₁ - m₂ - 2 * r) := by
          rw [mul_inv_rev, zpow_sub, zpow_sub]
          ext; simp only [Units.val_mul]; ring
    have hss : s₁ * s₂⁻¹ = 1 ∨ s₁ * s₂⁻¹ = -1 := by
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp
    by_contra hne0
    have hval := congrArg Units.val hq_eq
    rcases lt_trichotomy n 0 with hnlt | rfl | hngt
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, -2 * n = (k + 1 : ℕ) := ⟨(-2 * n - 1).toNat, by omega⟩
      have hmul : laurentToLambda (tLaurent ^ (k + 1)) *
          ((s₁ * s₂⁻¹ * qUnit ^ (m₁ - m₂ - 2 * r) : LambdaRingˣ) : LambdaRing) = 1 := by
        have ht : laurentToLambda (tLaurent ^ (k + 1)) = ((tUnit ^ (k + 1 : ℕ) : LambdaRingˣ) :
            LambdaRing) := by simp [← tElem_def]
        have hexp : ((k + 1 : ℕ) : ℤ) + 2 * n = 0 := by omega
        rw [ht, ← hval, ← Units.val_mul, ← zpow_natCast, ← zpow_add, hexp, zpow_zero,
          Units.val_one]
      rcases hss with hss1 | hss1
      · rw [hss1, one_mul, ← laurentToLambda_T, ← map_mul, ← map_one laurentToLambda] at hmul
        exact not_tLaurent_pow_succ_mul_unit_eq_one k _ (laurentToLambda_injective hmul)
      · rw [hss1, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul, ← laurentToLambda_T,
          ← map_neg, ← map_mul, ← map_one laurentToLambda] at hmul
        exact not_tLaurent_pow_succ_mul_unit_eq_one k _ (laurentToLambda_injective hmul)
    · exact hne0 rfl
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * n = (k + 1 : ℕ) := ⟨(2 * n - 1).toNat, by omega⟩
      have ht : ((tUnit ^ (2 * n) : LambdaRingˣ) : LambdaRing) =
          laurentToLambda (tLaurent ^ (k + 1)) := by
        rw [hk, zpow_natCast]; simp [← tElem_def]
      rw [ht] at hval
      rcases hss with hss1 | hss1
      · rw [hss1, one_mul, ← laurentToLambda_T] at hval
        have heq := laurentToLambda_injective hval
        exact not_tLaurent_pow_succ_mul_unit_eq_one k (T (-(m₁ - m₂ - 2 * r)))
          (by rw [heq, ← T_add, add_neg_cancel, T_zero])
      · rw [hss1, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul,
          ← laurentToLambda_T, ← map_neg] at hval
        have heq := laurentToLambda_injective hval
        exact not_tLaurent_pow_succ_mul_unit_eq_one k (-T (-(m₁ - m₂ - 2 * r)))
          (by rw [heq, neg_mul_neg, ← T_add, add_neg_cancel, T_zero])
  subst hn0
  simp only [zpow_zero, mul_one] at hu
  rw [← hu_eq, hsc_comm]
  refine ⟨r, ?_⟩
  rcases hu with huv | huv
  · left; congr 2; exact Units.ext huv
  · right; congr 2; exact Units.ext (by simpa using huv)

/-- Any `GL (Fin 2) LambdaRing` lift `G` of `pgl2qHom M` (`pglDet M = -1`) with determinant
`± q^m t` differs from `matNq * hjQMatrixGL cs` (where `M = pglN * hjPGL cs`) only by a signed
power `± q^r`. -/
theorem eq_qUnit_scalar_of_mk_eq_pgl2qHom {M : PGL(2, ℤ)} {cs : List ℤ}
    (hM : M = ModularGroup.pglN * hjPGL cs) {G : GL (Fin 2) LambdaRing}
    (hG : Matrix.ProjGenLinGroup.mk G = pgl2qHom M)
    {m : ℤ} {s : LambdaRingˣ} (hs : s = 1 ∨ s = -1)
    (hd : G.det = s * qUnit ^ m * tUnit) :
    ∃ r : ℤ,
      G = Matrix.GeneralLinearGroup.scalar (Fin 2) (qUnit ^ r) * (matNq * hjQMatrixGL cs) ∨
      G = Matrix.GeneralLinearGroup.scalar (Fin 2) (-qUnit ^ r) * (matNq * hjQMatrixGL cs) := by
  have hmk :
      Matrix.ProjGenLinGroup.mk G = Matrix.ProjGenLinGroup.mk (matNq * hjQMatrixGL cs) := by
    rw [hG, hM, mk_matNq_mul_hjQMatrixGL]
  have hd₂ : (matNq * hjQMatrixGL cs).det = (-1) * qUnit ^ (hjQExpSum cs - 1) * tUnit := by
    rw [map_mul, det_matNq, det_hjQMatrixGL]
    ext
    have hpow : ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) *
        ((qUnit ^ hjQExpSum cs : LambdaRingˣ) : LambdaRing) =
        ((qUnit ^ (hjQExpSum cs - 1) : LambdaRingˣ) : LambdaRing) := by
      rw [← zpow_neg_one qUnit, ← Units.val_mul, ← zpow_add,
        show (-1 : ℤ) + hjQExpSum cs = hjQExpSum cs - 1 by omega]
    simp only [Units.val_mul, Units.val_neg, Units.val_one]
    linear_combination -(tUnit : LambdaRing) * hpow
  exact eq_qUnit_scalar_of_mk_eq hmk hs (Or.inr rfl) hd hd₂

end Papers.arxiv_2503_02122
