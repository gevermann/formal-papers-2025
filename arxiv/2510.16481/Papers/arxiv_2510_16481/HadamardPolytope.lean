module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhangi Saraf, Narmada Varadarajan,
   "Integer points in dilates of polytopes", arXiv:2510.16481, https://arxiv.org/abs/2510.16481v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzExtension.Polytope

/-!
# Hadamard Matrix Columns, Hadamard Polytope, and Coordinate-Zero Projection

Formalization of the Section 2 setup and coordinate-zero projection for the Hadamard polytope
$P_{\mathrm{Had}} \subset \mathbb{R}^n$ ($n = 2^m$) from `arXiv:2510.16481`
(`main.tex`, lines 156–187 and 370–386):

1. **Ambient spaces & coordinate maps**: `coordEquivFin`, `euclideanEquivFin`, `PuncturedF2`.
2. **Hadamard matrix & basis**: `hadamardEntry`, `hadamardCol`, `hadamardOrthonormalBasis`.
3. **Hadamard polytope & supports**: `hadamardPolytope`, `hadamardPolytopeFin`, `coordSupp`,
   `vertexCoeff`, `vertexSupp`, `intLattice`, `hadamardIntPoints`, `hadamardIntCard`.
4. **Coordinate-zero projection $P_0$**: `projZero`, `liftWithCoordZero`, `hadamardProjVertex`,
   `hadamardProjPolytope`, `isFullDimSimplex_hadamardProjPolytope`, half-space characterizations,
   and `hadamardIntCard_eq_proj`.
5. **Concrete witnesses**: non-vacuity and separation theorems for $m = 0$ and $m = 2$.

## Main declarations

- `Papers.arxiv_2510_16481.coordEquivFin`, `Papers.arxiv_2510_16481.euclideanEquivFin`,
  `Papers.arxiv_2510_16481.PuncturedF2`
- `Papers.arxiv_2510_16481.hadamardEntry`, `Papers.arxiv_2510_16481.hadamardCol`,
  `Papers.arxiv_2510_16481.hadamardOrthonormalBasis`,
  `Papers.arxiv_2510_16481.hadamardPolytope`,
  `Papers.arxiv_2510_16481.hadamardPolytopeFin`,
  `Papers.arxiv_2510_16481.isPolytope_hadamardPolytope`
- `Papers.arxiv_2510_16481.coordSupp`, `Papers.arxiv_2510_16481.vertexCoeff`,
  `Papers.arxiv_2510_16481.vertexSupp`,
  `Papers.arxiv_2510_16481.eq_sum_vertexCoeff_smul_hadamardCol`,
  `Papers.arxiv_2510_16481.mem_hadamardPolytope_iff`,
  `Papers.arxiv_2510_16481.mem_smul_hadamardPolytope_iff`
- `Papers.arxiv_2510_16481.intLattice`, `Papers.arxiv_2510_16481.hadamardIntPoints`,
  `Papers.arxiv_2510_16481.hadamardIntCard`,
  `Papers.arxiv_2510_16481.hadamardIntPointsFin_ncard_eq`
- `Papers.arxiv_2510_16481.projZero`, `Papers.arxiv_2510_16481.liftWithCoordZero`,
  `Papers.arxiv_2510_16481.hadamardProjVertex`, `Papers.arxiv_2510_16481.hadamardProjPolytope`,
  `Papers.arxiv_2510_16481.isFullDimSimplex_hadamardProjPolytope`,
  `Papers.arxiv_2510_16481.mem_hadamardProjPolytope_iff`,
  `Papers.arxiv_2510_16481.mem_smul_hadamardProjPolytope_iff`,
  `Papers.arxiv_2510_16481.hadamardProjIntPoints`,
  `Papers.arxiv_2510_16481.hadamardIntCard_eq_proj`

## Source correspondence

`main.tex`, Section 2 (lines 156–187 and 370–386):
`hadamardEntry`, `hadamardCol`, `Definition` (`hadamardPolytope`), `coordSupp`, `vertexCoeff`,
`vertexSupp`, coordinate-zero projection `projZero`, `hadamardProjPolytope`, half-space
characterizations, and integer-point bijection `hadamardIntCard_eq_proj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_16481

open Set Finset
open scoped Pointwise InnerProductSpace

/-! ### Ambient coordinate equivalences and punctured index space -/

section Coordinates

/-- Explicit equivalence between `Fin m → ZMod 2` and `Fin (2 ^ m)` sending `0` to `0`. -/
@[nolint defsWithUnderscore]
def coordEquivFin : ∀ m : ℕ, (Fin m → ZMod 2) ≃ Fin (2 ^ m)
  | 0 =>
    { toFun := fun _ ↦ 0
      invFun := fun _ _ ↦ 0
      left_inv := fun a ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun j ↦ Fin.ext (by have := j.isLt; simp at this; omega) }
  | m + 1 =>
    let headTail : (Fin (m + 1) → ZMod 2) ≃ ZMod 2 × (Fin m → ZMod 2) :=
      { toFun := fun a ↦ (a 0, Fin.tail a)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := Fin.cons_self_tail
        right_inv := fun ⟨x, f⟩ ↦ by simp }
    headTail.trans <|
      ((ZMod.finEquiv 2).toEquiv.symm.prodCongr (coordEquivFin m)).trans <|
        finProdFinEquiv.trans (finCongr (pow_succ' 2 m).symm)

/-- The coordinate equivalence `coordEquivFin m` sends `0` to `0`. -/
@[simp]
theorem coordEquivFin_zero : ∀ m : ℕ, coordEquivFin m 0 = 0
  | 0 => rfl
  | m + 1 => by
    simp only [coordEquivFin, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.prodCongr_apply,
      Prod.map_apply]
    rw [show (0 : Fin (m + 1) → ZMod 2) 0 = 0 from rfl,
      show Fin.tail (0 : Fin (m + 1) → ZMod 2) = 0 from rfl,
      show (ZMod.finEquiv 2).toEquiv.symm 0 = (0 : Fin 2) from rfl, coordEquivFin_zero m]
    ext; simp [finProdFinEquiv]

/-- The inverse coordinate equivalence `(coordEquivFin m).symm` sends `0` to `0`. -/
@[simp]
theorem coordEquivFin_symm_zero (m : ℕ) : (coordEquivFin m).symm 0 = 0 := by
  apply (coordEquivFin m).injective; simp

/-- Linear isometric equivalence identifying `EuclideanSpace ℝ (Fin m → ZMod 2)` with
`EuclideanSpace ℝ (Fin (2 ^ m))` via `coordEquivFin m`. -/
@[nolint defsWithUnderscore]
noncomputable def euclideanEquivFin (m : ℕ) :
    EuclideanSpace ℝ (Fin m → ZMod 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 ^ m)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (coordEquivFin m)

/-- Coordinate evaluation of `euclideanEquivFin m v` at `j : Fin (2 ^ m)`. -/
@[simp]
theorem euclideanEquivFin_apply (m : ℕ) (v : EuclideanSpace ℝ (Fin m → ZMod 2))
    (j : Fin (2 ^ m)) : euclideanEquivFin m v j = v ((coordEquivFin m).symm j) := by rfl

/-- Coordinate evaluation of `(euclideanEquivFin m).symm w` at `a : Fin m → ZMod 2`. -/
@[simp]
theorem euclideanEquivFin_symm_apply (m : ℕ) (w : EuclideanSpace ℝ (Fin (2 ^ m)))
    (a : Fin m → ZMod 2) : (euclideanEquivFin m).symm w a = w (coordEquivFin m a) := by
  simp [euclideanEquivFin, Equiv.piCongrLeft']

/-- The `0`-th coordinate of `euclideanEquivFin m v` agrees with `v 0`. -/
theorem euclideanEquivFin_apply_zero (m : ℕ) (v : EuclideanSpace ℝ (Fin m → ZMod 2)) :
    euclideanEquivFin m v 0 = v 0 := by simp

/-- Punctured index type `Fin m → ZMod 2` excluding `0`, indexing `ℝ^{2^m - 1}`. -/
@[nolint defsWithUnderscore]
abbrev PuncturedF2 (m : ℕ) : Type := {a : Fin m → ZMod 2 // a ≠ 0}

end Coordinates

/-! ### Hadamard matrix entries, columns, and orthonormal basis -/

section HadamardMatrix

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma f2_add_eq_zero_iff {m : ℕ} (a b : Fin m → ZMod 2) : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg]; simp [funext_iff, ZMod.neg_eq_self_mod_two]

/-- Entry `(a, b)` of the `2^m × 2^m` Walsh–Hadamard matrix indexed by `Fin m → ZMod 2`. -/
@[nolint defsWithUnderscore]
def hadamardEntry {m : ℕ} (a b : Fin m → ZMod 2) : ℝ := (-1 : ℝ) ^ (dotProduct a b).val

/-- Definitional unfolding of `hadamardEntry`. -/
theorem hadamardEntry_def {m : ℕ} (a b : Fin m → ZMod 2) :
    hadamardEntry a b = (-1 : ℝ) ^ (dotProduct a b).val := by rfl

/-- Characterization of `hadamardEntry a b` as `if dotProduct a b = 0 then 1 else -1`. -/
@[simp, grind =]
theorem hadamardEntry_eq_ite {m : ℕ} (a b : Fin m → ZMod 2) :
    hadamardEntry a b = if dotProduct a b = 0 then 1 else -1 := by
  rw [hadamardEntry_def]; have hv1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_eq_zero_or_one (dotProduct a b) with h | h <;> simp [h, hv1]

/-- Symmetry of `hadamardEntry` in its two arguments. -/
theorem hadamardEntry_symm {m : ℕ} (a b : Fin m → ZMod 2) :
    hadamardEntry a b = hadamardEntry b a := by simp [dotProduct_comm]

/-- Left zero identity for `hadamardEntry`. -/
theorem hadamardEntry_zero_left {m : ℕ} (b : Fin m → ZMod 2) : hadamardEntry 0 b = 1 := by simp

/-- Right zero identity for `hadamardEntry`. -/
theorem hadamardEntry_zero_right {m : ℕ} (a : Fin m → ZMod 2) : hadamardEntry a 0 = 1 := by simp

/-- Multiplicativity of `hadamardEntry` under addition in the first argument. -/
theorem hadamardEntry_add_left {m : ℕ} (a a' b : Fin m → ZMod 2) :
    hadamardEntry (a + a') b = hadamardEntry a b * hadamardEntry a' b := by
  simp only [hadamardEntry_eq_ite, add_dotProduct]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one (dotProduct a b) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (dotProduct a' b) with h2 | h2 <;> simp [h1, h2, h11]

/-- Multiplicativity of `hadamardEntry` under addition in the second argument. -/
theorem hadamardEntry_add_right {m : ℕ} (a b b' : Fin m → ZMod 2) :
    hadamardEntry a (b + b') = hadamardEntry a b * hadamardEntry a b' := by
  rw [hadamardEntry_symm, hadamardEntry_add_left, hadamardEntry_symm b a,
    hadamardEntry_symm b' a]

/-- Self-product of `hadamardEntry a b` equals `1`. -/
theorem hadamardEntry_mul_self {m : ℕ} (a b : Fin m → ZMod 2) :
    hadamardEntry a b * hadamardEntry a b = 1 := by
  simp only [hadamardEntry_eq_ite]; split_ifs <;> norm_num

/-- Square of `hadamardEntry a b` equals `1`. -/
theorem hadamardEntry_sq {m : ℕ} (a b : Fin m → ZMod 2) : hadamardEntry a b ^ 2 = 1 := by
  rw [sq, hadamardEntry_mul_self]

/-- Absolute value of `hadamardEntry a b` equals `1`. -/
theorem abs_hadamardEntry {m : ℕ} (a b : Fin m → ZMod 2) : |hadamardEntry a b| = 1 := by
  simp only [hadamardEntry_eq_ite]; split_ifs <;> norm_num

/-- Every `hadamardEntry a b` is either `1` or `-1`. -/
theorem hadamardEntry_eq_one_or_neg_one {m : ℕ} (a b : Fin m → ZMod 2) :
    hadamardEntry a b = 1 ∨ hadamardEntry a b = -1 := by
  simp only [hadamardEntry_eq_ite]; split_ifs <;> simp

/-- Column vector `h_c ∈ EuclideanSpace ℝ (Fin m → ZMod 2)` of the Hadamard matrix. -/
@[nolint defsWithUnderscore]
def hadamardCol (m : ℕ) (c : Fin m → ZMod 2) : EuclideanSpace ℝ (Fin m → ZMod 2) :=
  WithLp.toLp 2 (fun a ↦ hadamardEntry a c)

/-- Coordinate evaluation of `hadamardCol m c`. -/
@[simp]
theorem hadamardCol_apply (m : ℕ) (c a : Fin m → ZMod 2) :
    hadamardCol m c a = hadamardEntry a c := by rfl

/-- The `0`-th column `hadamardCol m 0` is the all-ones vector. -/
@[simp]
theorem hadamardCol_zero (m : ℕ) :
    hadamardCol m 0 = WithLp.toLp 2 (fun _ : Fin m → ZMod 2 ↦ (1 : ℝ)) := by ext a; simp

/-- The `0`-th coordinate of every Hadamard column `hadamardCol m c` equals `1`. -/
theorem hadamardCol_apply_zero (m : ℕ) (c : Fin m → ZMod 2) : hadamardCol m c 0 = 1 := by simp

/-- Sum of entries in column `c` of the Hadamard matrix. -/
theorem sum_hadamardEntry_eq (m : ℕ) (c : Fin m → ZMod 2) :
    ∑ a : Fin m → ZMod 2, hadamardEntry a c = if c = 0 then (2 ^ m : ℝ) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp
  · simp only [hc, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    have hci : c i = 1 := (zmod2_eq_zero_or_one (c i)).resolve_left hi
    let e : Fin m → ZMod 2 := Pi.single i (1 : ZMod 2)
    have hec : dotProduct e c = 1 := by rw [dotProduct_comm]; simp [e, dotProduct_single, hci]
    have hed : hadamardEntry e c = -1 := by simp [hadamardEntry_eq_ite, hec]
    have hsum : (∑ a : Fin m → ZMod 2, hadamardEntry a c) =
        ∑ a : Fin m → ZMod 2, hadamardEntry (a + e) c :=
      (Equiv.sum_comp (Equiv.addRight e) fun a ↦ hadamardEntry a c).symm
    simp_rw [hadamardEntry_add_left, hed, mul_neg_one, Finset.sum_neg_distrib] at hsum; linarith

/-- Sum of entries in row `a` of the Hadamard matrix. -/
theorem sum_hadamardEntry_col_eq (m : ℕ) (a : Fin m → ZMod 2) :
    ∑ c : Fin m → ZMod 2, hadamardEntry a c = if a = 0 then (2 ^ m : ℝ) else 0 := by
  simp_rw [hadamardEntry_symm a]; exact sum_hadamardEntry_eq m a

/-- Inner product of two Hadamard columns `hadamardCol m c` and `hadamardCol m c'`. -/
theorem inner_hadamardCol_eq (m : ℕ) (c c' : Fin m → ZMod 2) :
    ⟪hadamardCol m c, hadamardCol m c'⟫_ℝ = if c = c' then (2 ^ m : ℝ) else 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hadamardCol_apply]
  have hprod : ∀ a : Fin m → ZMod 2,
      hadamardEntry a c' * hadamardEntry a c = hadamardEntry a (c + c') :=
    fun a ↦ by rw [mul_comm, ← hadamardEntry_add_right]
  simp_rw [hprod, sum_hadamardEntry_eq, f2_add_eq_zero_iff]

/-- Euclidean norm of a Hadamard column `hadamardCol m c`. -/
theorem norm_hadamardCol (m : ℕ) (c : Fin m → ZMod 2) :
    ‖hadamardCol m c‖ = (2 ^ m : ℝ) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_hadamardCol_eq]
  simp

/-- Sum of all `2^m` Hadamard columns equals `(2^m) • e_0`. -/
theorem sum_hadamardCol_eq (m : ℕ) :
    ∑ c : Fin m → ZMod 2, hadamardCol m c =
      EuclideanSpace.single (0 : Fin m → ZMod 2) (2 ^ m : ℝ) := by
  ext a; simp only [WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [hadamardCol_apply, sum_hadamardEntry_col_eq]; simp [PiLp.single_apply]

private lemma hadamard_expansion_aux (m : ℕ) (v : EuclideanSpace ℝ (Fin m → ZMod 2)) :
    v = ∑ c : Fin m → ZMod 2, (⟪v, hadamardCol m c⟫_ℝ / (2 ^ m : ℝ)) • hadamardCol m c := by
  have hv_inner : ∀ c, ⟪v, hadamardCol m c⟫_ℝ = ∑ b, v b * hadamardEntry b c := fun c ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hadamardCol_apply]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  ext a; simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hadamardCol_apply, hv_inner]
  have hterm : ∀ c, (∑ b, v b * hadamardEntry b c) / (2 ^ m : ℝ) * hadamardEntry a c =
      ∑ b, v b * (hadamardEntry a c * hadamardEntry b c) / (2 ^ m : ℝ) := fun c ↦ by
    rw [Finset.sum_div, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hinner : ∀ b, (∑ c, v b * (hadamardEntry a c * hadamardEntry b c) / (2 ^ m : ℝ)) =
      v b * (∑ c, hadamardEntry (a + b) c) / (2 ^ m : ℝ) := fun b ↦ by
    rw [← Finset.sum_div, ← Finset.mul_sum]; congr 2
    exact Finset.sum_congr rfl fun c _ ↦ (hadamardEntry_add_left a b c).symm
  simp_rw [hinner, sum_hadamardEntry_col_eq, f2_add_eq_zero_iff, mul_ite, mul_zero, ite_div,
    zero_div]
  simp [show (2 ^ m : ℝ) ≠ 0 by positivity]

/-- Orthonormal basis of `EuclideanSpace ℝ (Fin m → ZMod 2)` obtained by normalizing the Hadamard
columns by `(2 ^ m) ^ (-1 / 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def hadamardOrthonormalBasis (m : ℕ) :
    OrthonormalBasis (Fin m → ZMod 2) ℝ (EuclideanSpace ℝ (Fin m → ZMod 2)) :=
  OrthonormalBasis.mk
    (v := fun c : Fin m → ZMod 2 ↦ (2 ^ m : ℝ) ^ (-(1 / 2 : ℝ)) • hadamardCol m c)
    (by
      rw [orthonormal_iff_ite]; intro c c'
      rw [inner_smul_left, inner_smul_right, inner_hadamardCol_eq]
      split_ifs
      · have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
        simp only [RCLike.conj_to_real]
        rw [mul_left_comm, ← mul_assoc, ← Real.rpow_add hpos,
          show (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg hpos.le,
          Real.rpow_one, inv_mul_cancel₀ hpos.ne']
      · simp)
    (fun v _ ↦ by
      rw [hadamard_expansion_aux m v]
      refine Submodule.sum_mem _ fun c _ ↦ ?_
      have hpow : (2 ^ m : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := by positivity
      have hmem := Submodule.subset_span (R := ℝ) (s := Set.range fun c' : Fin m → ZMod 2 ↦
        (2 ^ m : ℝ) ^ (-(1 / 2 : ℝ)) • hadamardCol m c') ⟨c, rfl⟩
      have hcol : hadamardCol m c ∈ Submodule.span ℝ (Set.range fun c' : Fin m → ZMod 2 ↦
          (2 ^ m : ℝ) ^ (-(1 / 2 : ℝ)) • hadamardCol m c') := by
        have hsm := Submodule.smul_mem _ ((2 ^ m : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hpow, one_smul] at hsm
      exact Submodule.smul_mem _ _ hcol)

/-- Evaluation of the orthonormal basis `hadamardOrthonormalBasis m` at `c`. -/
@[simp]
theorem hadamardOrthonormalBasis_apply (m : ℕ) (c : Fin m → ZMod 2) :
    hadamardOrthonormalBasis m c = (2 ^ m : ℝ) ^ (-(1 / 2 : ℝ)) • hadamardCol m c := by
  rw [hadamardOrthonormalBasis, OrthonormalBasis.coe_mk]

/-- The Hadamard columns `{hadamardCol m c | c : Fin m → ZMod 2}` are linearly independent over
`ℝ`. -/
theorem linearIndependent_hadamardCol (m : ℕ) : LinearIndependent ℝ (hadamardCol m) := by
  have hli : LinearIndependent ℝ (hadamardOrthonormalBasis m) :=
    (hadamardOrthonormalBasis m).toBasis.linearIndependent
  have hscale : (hadamardCol m) = fun c ↦ ((Units.mk0 ((2 ^ m : ℝ) ^ (1 / 2 : ℝ))
      (by positivity) : ℝˣ) • (hadamardOrthonormalBasis m c)) := by
    ext c a
    simp only [hadamardOrthonormalBasis_apply, Units.smul_def, Units.val_mk0, PiLp.smul_apply,
      smul_eq_mul]
    rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < (2 ^ m : ℝ))]; norm_num
  rw [hscale]; exact hli.units_smul _

/-- The Hadamard columns `{hadamardCol m c | c : Fin m → ZMod 2}` are affinely independent. -/
theorem affineIndependent_hadamardCol (m : ℕ) : AffineIndependent ℝ (hadamardCol m) :=
  (linearIndependent_hadamardCol m).affineIndependent

end HadamardMatrix

/-! ### Hadamard polytope `P_Had` -/

section HadamardPolytopeDef

/-- The Hadamard polytope $P_{\mathrm{Had}} \subset \mathbb{R}^{2^m}$ (`main.tex`, Section 2
Definition), defined as the convex hull of the columns of the $2^m \times 2^m$ Hadamard matrix. -/
@[nolint defsWithUnderscore]
def hadamardPolytope (m : ℕ) : Set (EuclideanSpace ℝ (Fin m → ZMod 2)) :=
  convexHull ℝ (Set.range (hadamardCol m))

/-- Definitional unfolding of `hadamardPolytope`. -/
theorem hadamardPolytope_def (m : ℕ) :
    hadamardPolytope m = convexHull ℝ (Set.range (hadamardCol m)) := by rfl

/-- Image of `hadamardPolytope m` in `EuclideanSpace ℝ (Fin (2 ^ m))` via `euclideanEquivFin`. -/
@[nolint defsWithUnderscore]
noncomputable def hadamardPolytopeFin (m : ℕ) : Set (EuclideanSpace ℝ (Fin (2 ^ m))) :=
  euclideanEquivFin m '' hadamardPolytope m

/-- Definitional unfolding of `hadamardPolytopeFin`. -/
theorem hadamardPolytopeFin_def (m : ℕ) :
    hadamardPolytopeFin m = euclideanEquivFin m '' hadamardPolytope m := by rfl

/-- Every Hadamard column `hadamardCol m c` belongs to `hadamardPolytope m`. -/
theorem hadamardCol_mem_hadamardPolytope (m : ℕ) (c : Fin m → ZMod 2) :
    hadamardCol m c ∈ hadamardPolytope m := subset_convexHull ℝ _ ⟨c, rfl⟩

/-- `hadamardPolytope m` is a convex polytope (`EuclideanGeometry.IsPolytope`). -/
theorem isPolytope_hadamardPolytope (m : ℕ) :
    EuclideanGeometry.IsPolytope (hadamardPolytope m) := by
  classical
  exact EuclideanGeometry.isPolytope_iff.mpr
    ⟨Finset.univ.image (hadamardCol m), by simp [hadamardPolytope_def]⟩

/-- `hadamardPolytope m` is convex. -/
theorem convex_hadamardPolytope (m : ℕ) : Convex ℝ (hadamardPolytope m) :=
  (isPolytope_hadamardPolytope m).convex

/-- `hadamardPolytope m` is compact. -/
theorem isCompact_hadamardPolytope (m : ℕ) : IsCompact (hadamardPolytope m) :=
  (isPolytope_hadamardPolytope m).isCompact

/-- `hadamardPolytope m` is closed. -/
theorem isClosed_hadamardPolytope (m : ℕ) : IsClosed (hadamardPolytope m) :=
  (isPolytope_hadamardPolytope m).isClosed

/-- `hadamardPolytope m` is metrically bounded. -/
theorem isBounded_hadamardPolytope (m : ℕ) : Bornology.IsBounded (hadamardPolytope m) :=
  (isPolytope_hadamardPolytope m).isBounded

/-- `hadamardPolytope m` is contained in the unit hypercube `[-1, 1] ^ (2^m)`. -/
theorem hadamardPolytope_subset_box (m : ℕ) :
    hadamardPolytope m ⊆
      {v : EuclideanSpace ℝ (Fin m → ZMod 2) | ∀ a, v a ∈ Set.Icc (-1 : ℝ) 1} := by
  have hconv :
      Convex ℝ {v : EuclideanSpace ℝ (Fin m → ZMod 2) | ∀ a, v a ∈ Set.Icc (-1 : ℝ) 1} := by
    convert convex_iInter fun a : Fin m → ZMod 2 ↦
      (convex_Icc (-1 : ℝ) 1).linear_preimage (EuclideanSpace.projₗ a) using 1
    ext v; simp
  refine convexHull_min ?_ hconv
  rintro _ ⟨c, rfl⟩ a; simp only [hadamardCol_apply, hadamardEntry_eq_ite, Set.mem_Icc]
  split_ifs <;> norm_num

/-- Every coordinate of `v ∈ hadamardPolytope m` satisfies `|v a| ≤ 1`. -/
theorem abs_apply_le_of_mem_hadamardPolytope {m : ℕ}
    {v : EuclideanSpace ℝ (Fin m → ZMod 2)} (hv : v ∈ hadamardPolytope m) (a : Fin m → ZMod 2) :
    |v a| ≤ 1 := abs_le.mpr (hadamardPolytope_subset_box m hv a)

end HadamardPolytopeDef

/-! ### Coordinate support, vertex coefficients, and unique expansion -/

section SupportsAndCoefficients

/-- Coordinate support `supp(v) = {a | v a ≠ 0}` of a vector `v : EuclideanSpace ℝ ι`. -/
@[expose, nolint defsWithUnderscore]
def coordSupp {ι : Type*} (v : EuclideanSpace ℝ ι) : Set ι := {a | v a ≠ 0}

/-- Definitional unfolding of `coordSupp`. -/
theorem coordSupp_def {ι : Type*} (v : EuclideanSpace ℝ ι) : coordSupp v = {a | v a ≠ 0} := by rfl

/-- Membership characterization for `coordSupp`. -/
@[simp, grind =]
theorem mem_coordSupp_iff {ι : Type*} {v : EuclideanSpace ℝ ι} {a : ι} :
    a ∈ coordSupp v ↔ v a ≠ 0 := by exact Iff.rfl

/-- Coefficient `t_c(v) = ⟪v, h_c⟫ / 2^m` of `v` in the Hadamard column basis. -/
@[nolint defsWithUnderscore]
noncomputable def vertexCoeff (m : ℕ) (v : EuclideanSpace ℝ (Fin m → ZMod 2))
    (c : Fin m → ZMod 2) : ℝ := ⟪v, hadamardCol m c⟫_ℝ / (2 ^ m : ℝ)

/-- Definitional unfolding of `vertexCoeff`. -/
theorem vertexCoeff_def (m : ℕ) (v : EuclideanSpace ℝ (Fin m → ZMod 2)) (c : Fin m → ZMod 2) :
    vertexCoeff m v c = ⟪v, hadamardCol m c⟫_ℝ / (2 ^ m : ℝ) := by rfl

/-- Vertex support `T(v) = {c | vertexCoeff m v c ≠ 0}` of `v` in the Hadamard column basis. -/
@[nolint defsWithUnderscore]
def vertexSupp (m : ℕ) (v : EuclideanSpace ℝ (Fin m → ZMod 2)) : Set (Fin m → ZMod 2) :=
  {c | vertexCoeff m v c ≠ 0}

/-- Definitional unfolding of `vertexSupp`. -/
theorem vertexSupp_def (m : ℕ) (v : EuclideanSpace ℝ (Fin m → ZMod 2)) :
    vertexSupp m v = {c | vertexCoeff m v c ≠ 0} := by rfl

/-- Membership characterization for `vertexSupp`. -/
@[simp, grind =]
theorem mem_vertexSupp_iff {m : ℕ} {v : EuclideanSpace ℝ (Fin m → ZMod 2)} {c : Fin m → ZMod 2} :
    c ∈ vertexSupp m v ↔ vertexCoeff m v c ≠ 0 := by exact Iff.rfl

/-- Every vector `v` expands uniquely in the Hadamard column basis via `vertexCoeff`. -/
theorem eq_sum_vertexCoeff_smul_hadamardCol (m : ℕ) (v : EuclideanSpace ℝ (Fin m → ZMod 2)) :
    v = ∑ c : Fin m → ZMod 2, vertexCoeff m v c • hadamardCol m c := hadamard_expansion_aux m v

/-- If `v = ∑ c, t c • hadamardCol m c`, then `vertexCoeff m v c = t c`. -/
theorem vertexCoeff_eq_of_eq_sum {m : ℕ} {v : EuclideanSpace ℝ (Fin m → ZMod 2)}
    {t : (Fin m → ZMod 2) → ℝ} (hv : v = ∑ c, t c • hadamardCol m c) (c : Fin m → ZMod 2) :
    vertexCoeff m v c = t c := by
  have hpow : (2 ^ m : ℝ) ≠ 0 := by positivity
  rw [vertexCoeff_def, hv, sum_inner]; simp_rw [inner_smul_left, inner_hadamardCol_eq]; simp [hpow]

/-- The sum of all vertex coefficients of `v` equals its `0`-th coordinate `v 0`. -/
theorem sum_vertexCoeff_eq_apply_zero (m : ℕ) (v : EuclideanSpace ℝ (Fin m → ZMod 2)) :
    ∑ c : Fin m → ZMod 2, vertexCoeff m v c = v 0 := by
  conv_rhs => rw [eq_sum_vertexCoeff_smul_hadamardCol m v]
  simp [WithLp.ofLp_sum, Finset.sum_apply]

private lemma vertexCoeff_smul (m : ℕ) (r : ℝ) (v : EuclideanSpace ℝ (Fin m → ZMod 2))
    (c : Fin m → ZMod 2) : vertexCoeff m (r • v) c = r * vertexCoeff m v c := by
  simp [vertexCoeff_def, inner_smul_left, mul_div_assoc]

/-- Characterization of membership in `hadamardPolytope m` via `vertexCoeff`. -/
theorem mem_hadamardPolytope_iff {m : ℕ} {v : EuclideanSpace ℝ (Fin m → ZMod 2)} :
    v ∈ hadamardPolytope m ↔
      (∀ c : Fin m → ZMod 2, 0 ≤ vertexCoeff m v c) ∧
        ∑ c : Fin m → ZMod 2, vertexCoeff m v c = 1 := by
  classical
  constructor
  · intro hv
    let s : Finset (EuclideanSpace ℝ (Fin m → ZMod 2)) := Finset.univ.image (hadamardCol m)
    have hs : (s : Set (EuclideanSpace ℝ (Fin m → ZMod 2))) = Set.range (hadamardCol m) := by
      simp [s]
    rw [hadamardPolytope_def, ← hs] at hv
    obtain ⟨w, hw_nn, hw_sum, rfl⟩ := Finset.mem_convexHull'.mp hv
    have hinj : Function.Injective (hadamardCol m) := (linearIndependent_hadamardCol m).injective
    have hsum_v : ∑ x ∈ s, w x • x = ∑ c, w (hadamardCol m c) • hadamardCol m c :=
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)
    have hcoeff : ∀ c, vertexCoeff m (∑ x ∈ s, w x • x) c = w (hadamardCol m c) :=
      vertexCoeff_eq_of_eq_sum hsum_v
    exact ⟨fun c ↦ hcoeff c ▸ hw_nn _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)),
      by simp_rw [hcoeff]; simpa [s, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)] using hw_sum⟩
  · rintro ⟨hnn, hsum⟩; rw [eq_sum_vertexCoeff_smul_hadamardCol m v]
    exact (convex_hadamardPolytope m).sum_mem (fun c _ ↦ hnn c) hsum
      fun c _ ↦ hadamardCol_mem_hadamardPolytope m c

/-- Characterization of membership in the dilate `d • hadamardPolytope m` for `0 ≤ d`. -/
theorem mem_smul_hadamardPolytope_iff {m : ℕ} {d : ℝ} (hd : 0 ≤ d)
    {v : EuclideanSpace ℝ (Fin m → ZMod 2)} :
    v ∈ d • hadamardPolytope m ↔
      (∀ c : Fin m → ZMod 2, 0 ≤ vertexCoeff m v c) ∧
        ∑ c : Fin m → ZMod 2, vertexCoeff m v c = d := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · have hne : (hadamardPolytope m).Nonempty :=
      ⟨hadamardCol m 0, hadamardCol_mem_hadamardPolytope m 0⟩
    rw [zero_smul_set hne, Set.mem_zero]
    exact ⟨by rintro rfl; simp [vertexCoeff_def], fun ⟨hnn, hsum⟩ ↦ by
      have hzero : ∀ c, vertexCoeff m v c = 0 := fun c ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ ↦ hnn c')).mp hsum c (Finset.mem_univ c)
      rw [eq_sum_vertexCoeff_smul_hadamardCol m v]; simp [hzero]⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hd_pos.ne', mem_hadamardPolytope_iff]
    simp_rw [vertexCoeff_smul, ← Finset.mul_sum]
    have hinv_pos : 0 < d⁻¹ := inv_pos.mpr hd_pos
    exact ⟨fun ⟨hnn, hsum⟩ ↦ ⟨fun c ↦ (mul_nonneg_iff_of_pos_left hinv_pos).mp (hnn c),
        by rwa [inv_mul_eq_iff_eq_mul₀ hd_pos.ne', mul_one] at hsum⟩,
      fun ⟨hnn, hsum⟩ ↦ ⟨fun c ↦ mul_nonneg hinv_pos.le (hnn c),
        by rw [hsum, inv_mul_cancel₀ hd_pos.ne']⟩⟩

/-- Every point `v ∈ d • hadamardPolytope m` (`0 ≤ d`) has `0`-th coordinate equal to `d`. -/
theorem apply_zero_eq_of_mem_smul_hadamardPolytope {m : ℕ} {d : ℝ} (hd : 0 ≤ d)
    {v : EuclideanSpace ℝ (Fin m → ZMod 2)} (hv : v ∈ d • hadamardPolytope m) :
    v 0 = d := by
  rw [← sum_vertexCoeff_eq_apply_zero, ((mem_smul_hadamardPolytope_iff hd).mp hv).2]

end SupportsAndCoefficients

/-! ### Integer lattice points in dilates of the Hadamard polytope -/

section IntegerLattice

/-- Integer lattice `ℤ^ι` inside `EuclideanSpace ℝ ι`. -/
@[expose, nolint defsWithUnderscore]
def intLattice (ι : Type*) : Set (EuclideanSpace ℝ ι) := {v | ∀ a, ∃ k : ℤ, v a = (k : ℝ)}

/-- Definitional unfolding of `intLattice`. -/
theorem intLattice_def (ι : Type*) :
    intLattice ι = {v : EuclideanSpace ℝ ι | ∀ a, ∃ k : ℤ, v a = (k : ℝ)} := by rfl

/-- Membership characterization for `intLattice`. -/
@[simp, grind =]
theorem mem_intLattice_iff {ι : Type*} {v : EuclideanSpace ℝ ι} :
    v ∈ intLattice ι ↔ ∀ a, ∃ k : ℤ, v a = (k : ℝ) := by exact Iff.rfl

private lemma zero_mem_intLattice (ι : Type*) : (0 : EuclideanSpace ℝ ι) ∈ intLattice ι :=
  fun _ ↦ ⟨0, by simp⟩

private lemma add_mem_intLattice {ι : Type*} {u v : EuclideanSpace ℝ ι}
    (hu : u ∈ intLattice ι) (hv : v ∈ intLattice ι) : u + v ∈ intLattice ι := fun a ↦ by
  obtain ⟨k₁, hk₁⟩ := hu a; obtain ⟨k₂, hk₂⟩ := hv a; exact ⟨k₁ + k₂, by simp [hk₁, hk₂]⟩

private lemma hadamardCol_mem_intLattice (m : ℕ) (c : Fin m → ZMod 2) :
    hadamardCol m c ∈ intLattice (Fin m → ZMod 2) := fun a ↦ by
  rw [hadamardCol_apply]
  rcases hadamardEntry_eq_one_or_neg_one a c with h | h <;>
    [exact ⟨1, by rw [h]; norm_num⟩; exact ⟨-1, by rw [h]; norm_num⟩]

private lemma natSmul_hadamardCol_zero_mem_intLattice (m k : ℕ) :
    (k : ℝ) • hadamardCol m 0 ∈ intLattice (Fin m → ZMod 2) := fun _ ↦ ⟨(k : ℤ), by simp⟩

/-- Set of integer lattice points in the `d`-th dilate `(d : ℝ) • hadamardPolytope m`. -/
@[expose, nolint defsWithUnderscore]
def hadamardIntPoints (m d : ℕ) : Set (EuclideanSpace ℝ (Fin m → ZMod 2)) :=
  ((d : ℝ) • hadamardPolytope m) ∩ intLattice _

/-- Definitional unfolding of `hadamardIntPoints`. -/
theorem hadamardIntPoints_def (m d : ℕ) :
    hadamardIntPoints m d = ((d : ℝ) • hadamardPolytope m) ∩ intLattice _ := by rfl

/-- Membership characterization for `hadamardIntPoints`. -/
@[simp, grind =]
theorem mem_hadamardIntPoints_iff {m d : ℕ} {v : EuclideanSpace ℝ (Fin m → ZMod 2)} :
    v ∈ hadamardIntPoints m d ↔
      v ∈ (d : ℝ) • hadamardPolytope m ∧ v ∈ intLattice (Fin m → ZMod 2) := by exact Iff.rfl

/-- There are only finitely many integer points in `(d : ℝ) • hadamardPolytope m`. -/
theorem finite_hadamardIntPoints (m d : ℕ) : (hadamardIntPoints m d).Finite := by
  let B := Finset.Icc (-(d : ℤ)) (d : ℤ)
  refine (Set.finite_range (fun g : (Fin m → ZMod 2) → B ↦
    WithLp.toLp 2 (fun a ↦ ((g a : ℤ) : ℝ)))).subset fun v hv ↦ ?_
  obtain ⟨⟨u, hu, rfl⟩, hv_int⟩ := hv
  have hbd : ∀ a, ∃ k : ℤ, ((d : ℝ) • u) a = (k : ℝ) ∧ k ∈ B := fun a ↦ by
    obtain ⟨k, hk⟩ := hv_int a
    have habs : |(k : ℝ)| ≤ (d : ℝ) := by
      rw [← hk, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      simpa using mul_le_mul_of_nonneg_left (abs_apply_le_of_mem_hadamardPolytope hu a)
        (Nat.cast_nonneg d)
    exact ⟨k, hk, Finset.mem_Icc.mpr (by exact_mod_cast abs_le.mp habs)⟩
  choose k hk_eq hk_mem using hbd
  exact ⟨fun a ↦ ⟨k a, hk_mem a⟩, by ext a; exact (hk_eq a).symm⟩

/-- Number of integer points `|d P_Had ∩ ℤ^n|` in the `d`-th dilate of the Hadamard polytope. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hadamardIntCard (m d : ℕ) : ℕ := (hadamardIntPoints m d).ncard

/-- Definitional unfolding of `hadamardIntCard`. -/
theorem hadamardIntCard_def (m d : ℕ) :
    hadamardIntCard m d = (hadamardIntPoints m d).ncard := by rfl

/-- At dilation factor `d = 0`, there is exactly one integer point (the origin). -/
@[simp]
theorem hadamardIntCard_zero (m : ℕ) : hadamardIntCard m 0 = 1 := by
  have hne : (hadamardPolytope m).Nonempty :=
    ⟨hadamardCol m 0, hadamardCol_mem_hadamardPolytope m 0⟩
  have hpts : hadamardIntPoints m 0 = {0} := by
    rw [hadamardIntPoints_def, Nat.cast_zero, zero_smul_set hne]
    ext v; simp only [Set.mem_inter_iff, Set.mem_zero, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ zero_mem_intLattice _⟩⟩
  rw [hadamardIntCard_def, hpts, Set.ncard_singleton]

/-- Every dilate `(d : ℝ) • hadamardPolytope m` contains at least one integer point. -/
theorem one_le_hadamardIntCard (m d : ℕ) : 1 ≤ hadamardIntCard m d :=
  (Set.ncard_pos (finite_hadamardIntPoints m d)).mpr ⟨(d : ℝ) • hadamardCol m 0,
    Set.smul_mem_smul_set (hadamardCol_mem_hadamardPolytope m 0),
    natSmul_hadamardCol_zero_mem_intLattice m d⟩

/-- Monotonicity of `hadamardIntCard m d` in the dilation parameter `d`. -/
theorem hadamardIntCard_mono (m : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    hadamardIntCard m d₁ ≤ hadamardIntCard m d₂ := by
  let shift : EuclideanSpace ℝ (Fin m → ZMod 2) := ((d₂ - d₁ : ℕ) : ℝ) • hadamardCol m 0
  refine Set.ncard_le_ncard_of_injOn (fun v ↦ v + shift) ?_
    (fun _ _ _ _ hEq ↦ add_right_cancel hEq) (finite_hadamardIntPoints m d₂)
  intro v ⟨hvP, hvZ⟩
  have hvC := (mem_smul_hadamardPolytope_iff (Nat.cast_nonneg d₁)).mp hvP
  have hcoeff : ∀ c, vertexCoeff m (v + shift) c =
      vertexCoeff m v c + if c = 0 then ((d₂ - d₁ : ℕ) : ℝ) else 0 := fun c ↦ by
    rw [vertexCoeff_def, inner_add_left, add_div, ← vertexCoeff_def]; congr 1
    simp only [shift, inner_smul_left, RCLike.conj_to_real, inner_hadamardCol_eq,
      eq_comm (a := (0 : Fin m → ZMod 2))]
    split_ifs
    · field_simp [show (2 ^ m : ℝ) ≠ 0 by positivity]
    · simp
  refine ⟨(mem_smul_hadamardPolytope_iff (Nat.cast_nonneg d₂)).mpr ⟨?_, ?_⟩,
    add_mem_intLattice hvZ (natSmul_hadamardCol_zero_mem_intLattice m (d₂ - d₁))⟩
  · intro c; rw [hcoeff c]; split_ifs <;> linarith [hvC.1 c, Nat.cast_nonneg (α := ℝ) (d₂ - d₁)]
  · simp_rw [hcoeff]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, hvC.2]; norm_cast; omega

/-- The integer-point count in `Fin (2 ^ m)` coordinates equals `hadamardIntCard m d`. -/
theorem hadamardIntPointsFin_ncard_eq (m d : ℕ) :
    (((d : ℝ) • hadamardPolytopeFin m) ∩ intLattice (Fin (2 ^ m))).ncard = hadamardIntCard m d := by
  have himg : ((d : ℝ) • hadamardPolytopeFin m) ∩ intLattice (Fin (2 ^ m)) =
      euclideanEquivFin m '' hadamardIntPoints m d := by
    ext w; constructor
    · rintro ⟨⟨_, ⟨v, hvP, rfl⟩, rfl⟩, hwZ⟩
      refine ⟨(d : ℝ) • v, ⟨Set.smul_mem_smul_set hvP, fun a ↦ ?_⟩,
        (map_smul (euclideanEquivFin m) (d : ℝ) v).symm⟩
      obtain ⟨k, hk⟩ := hwZ (coordEquivFin m a); exact ⟨k, by simpa [map_smul] using hk⟩
    · rintro ⟨v, ⟨⟨u, huP, rfl⟩, hvZ⟩, rfl⟩
      exact ⟨⟨euclideanEquivFin m u, ⟨u, huP, rfl⟩,
          (map_smul (euclideanEquivFin m) (d : ℝ) u).symm⟩,
        fun j ↦ by simpa using hvZ ((coordEquivFin m).symm j)⟩
  rw [himg, Set.ncard_image_of_injective _ (euclideanEquivFin m).injective, hadamardIntCard_def]

end IntegerLattice

/-! ### Coordinate-zero projection `P_0` -/

section ProjectionZero

/-- Linear projection `ℝ^{2^m} → ℝ^{2^m - 1}` dropping the `0`-th coordinate. -/
@[nolint defsWithUnderscore]
def projZero (m : ℕ) :
    EuclideanSpace ℝ (Fin m → ZMod 2) →ₗ[ℝ] EuclideanSpace ℝ (PuncturedF2 m) where
  toFun v := WithLp.toLp 2 (fun a : PuncturedF2 m ↦ v a.1)
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Coordinate evaluation of `projZero m v`. -/
@[simp]
theorem projZero_apply (m : ℕ) (v : EuclideanSpace ℝ (Fin m → ZMod 2)) (a : PuncturedF2 m) :
    projZero m v a = v a.1 := by rfl

/-- Lift `(r, x) ∈ ℝ × EuclideanSpace ℝ (PuncturedF2 m)` back to `EuclideanSpace ℝ (Fin m → ZMod 2)`
by placing `r` at coordinate `0`. -/
@[nolint defsWithUnderscore]
def liftWithCoordZero (m : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (PuncturedF2 m)) :
    EuclideanSpace ℝ (Fin m → ZMod 2) :=
  WithLp.toLp 2 (fun a : Fin m → ZMod 2 ↦ if h : a = 0 then r else x ⟨a, h⟩)

/-- Coordinate evaluation of `liftWithCoordZero m r x`. -/
theorem liftWithCoordZero_apply (m : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (PuncturedF2 m))
    (a : Fin m → ZMod 2) : liftWithCoordZero m r x a = if h : a = 0 then r else x ⟨a, h⟩ := by rfl

/-- Evaluation of `liftWithCoordZero m r x` at coordinate `0`. -/
@[simp]
theorem liftWithCoordZero_apply_zero (m : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (PuncturedF2 m)) :
    liftWithCoordZero m r x 0 = r := by simp [liftWithCoordZero_apply]

/-- Evaluation of `liftWithCoordZero m r x` at a nonzero coordinate `a ≠ 0`. -/
@[simp]
theorem liftWithCoordZero_apply_of_ne (m : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (PuncturedF2 m))
    {a : Fin m → ZMod 2} (ha : a ≠ 0) : liftWithCoordZero m r x a = x ⟨a, ha⟩ := by
  simp [liftWithCoordZero_apply, ha]

/-- Evaluation of `liftWithCoordZero m r x` at `a.1` for `a : PuncturedF2 m`. -/
theorem liftWithCoordZero_apply_subtype (m : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (PuncturedF2 m))
    (a : PuncturedF2 m) : liftWithCoordZero m r x a.1 = x a :=
  liftWithCoordZero_apply_of_ne m r x a.2

/-- Projecting a lifted vector recovers `x`. -/
@[simp]
theorem projZero_liftWithCoordZero (m : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (PuncturedF2 m)) :
    projZero m (liftWithCoordZero m r x) = x := by ext a; simp [liftWithCoordZero_apply_subtype]

/-- Lifting `projZero m v` with `0`-th coordinate `v 0` recovers `v`. -/
@[simp]
theorem liftWithCoordZero_projZero (m : ℕ) (v : EuclideanSpace ℝ (Fin m → ZMod 2)) :
    liftWithCoordZero m (v 0) (projZero m v) = v := by ext a; by_cases ha : a = 0 <;> simp [ha]

/-- Projected Hadamard column `projZero m (hadamardCol m c)`. -/
@[nolint defsWithUnderscore]
def hadamardProjVertex (m : ℕ) (c : Fin m → ZMod 2) : EuclideanSpace ℝ (PuncturedF2 m) :=
  projZero m (hadamardCol m c)

/-- Definitional unfolding of `hadamardProjVertex`. -/
theorem hadamardProjVertex_def (m : ℕ) (c : Fin m → ZMod 2) :
    hadamardProjVertex m c = projZero m (hadamardCol m c) := by rfl

/-- Coordinate evaluation of `hadamardProjVertex m c`. -/
@[simp]
theorem hadamardProjVertex_apply (m : ℕ) (c : Fin m → ZMod 2) (a : PuncturedF2 m) :
    hadamardProjVertex m c a = hadamardEntry a.1 c := by rfl

/-- Projected Hadamard polytope $P_0 = \mathrm{proj}_0(P_{\mathrm{Had}})$. -/
@[nolint defsWithUnderscore]
def hadamardProjPolytope (m : ℕ) : Set (EuclideanSpace ℝ (PuncturedF2 m)) :=
  projZero m '' hadamardPolytope m

/-- Definitional unfolding of `hadamardProjPolytope`. -/
theorem hadamardProjPolytope_def (m : ℕ) :
    hadamardProjPolytope m = projZero m '' hadamardPolytope m := by rfl

/-- `hadamardProjPolytope m` equals the convex hull of the projected Hadamard vertices. -/
theorem hadamardProjPolytope_eq_convexHull (m : ℕ) :
    hadamardProjPolytope m = convexHull ℝ (Set.range (hadamardProjVertex m)) := by
  rw [hadamardProjPolytope_def, hadamardPolytope_def, LinearMap.image_convexHull]
  congr 1; ext x; simp [hadamardProjVertex_def]

/-- The projected Hadamard vertices `hadamardProjVertex m` are affinely independent over `ℝ`. -/
theorem affineIndependent_hadamardProjVertex (m : ℕ) :
    AffineIndependent ℝ (hadamardProjVertex m) := by
  rw [affineIndependent_iff_of_fintype]; intro w hw hsum c
  rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw] at hsum
  have h0 : ∑ c' : Fin m → ZMod 2, w c' • hadamardCol m c' = 0 := by
    have hproj : projZero m (∑ c' : Fin m → ZMod 2, w c' • hadamardCol m c') = 0 := by
      simpa [map_sum, map_smul, hadamardProjVertex_def] using hsum
    ext a; by_cases ha : a = 0
    · subst ha; simp [WithLp.ofLp_sum, Finset.sum_apply, hw]
    · simpa using congrArg (fun x : EuclideanSpace ℝ (PuncturedF2 m) ↦ x ⟨a, ha⟩) hproj
  exact Fintype.linearIndependent_iff.mp (linearIndependent_hadamardCol m) w h0 c

private lemma card_puncturedF2_add_one (m : ℕ) :
    Fintype.card (PuncturedF2 m) + 1 = Fintype.card (Fin m → ZMod 2) := by
  have hcompl := Fintype.card_subtype_compl (fun a : Fin m → ZMod 2 ↦ a ≠ 0)
  have hzero : Fintype.card {a : Fin m → ZMod 2 // ¬(a ≠ 0)} = 1 := by
    have e : {a : Fin m → ZMod 2 // ¬(a ≠ 0)} ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨0, not_not.mpr rfl⟩,
        fun ⟨a, ha⟩ ↦ Subtype.ext (not_not.mp ha).symm, fun _ ↦ rfl⟩
    rw [Fintype.card_congr e, Fintype.card_unit]
  change Fintype.card {a : Fin m → ZMod 2 // a ≠ 0} + 1 = Fintype.card (Fin m → ZMod 2); omega

/-- `hadamardProjPolytope m` is a full-dimensional simplex in `EuclideanSpace ℝ (PuncturedF2 m)`
for every `m : ℕ` (including `m = 0`). -/
theorem isFullDimSimplex_hadamardProjPolytope (m : ℕ) :
    EuclideanGeometry.IsFullDimSimplex (hadamardProjPolytope m) := by
  classical
  have hinj : Function.Injective (hadamardProjVertex m) :=
    (affineIndependent_hadamardProjVertex m).injective
  let s : Finset (EuclideanSpace ℝ (PuncturedF2 m)) := Finset.univ.image (hadamardProjVertex m)
  have hs_coe : (s : Set (EuclideanSpace ℝ (PuncturedF2 m))) =
      Set.range (hadamardProjVertex m) := by simp [s]
  refine EuclideanGeometry.isFullDimSimplex_iff_card.mpr ⟨s, ?_, ?_, ?_⟩
  · let e : (Fin m → ZMod 2) ≃ s :=
      (Equiv.ofInjective (hadamardProjVertex m) hinj).trans (Set.equivOfEq hs_coe.symm)
    exact (affineIndependent_equiv e).mp (affineIndependent_hadamardProjVertex m)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, finrank_euclideanSpace,
      card_puncturedF2_add_one]
  · rw [hs_coe, hadamardProjPolytope_eq_convexHull]

private lemma inner_liftWithCoordZero_hadamardCol (m : ℕ) (r : ℝ)
    (x : EuclideanSpace ℝ (PuncturedF2 m)) (c : Fin m → ZMod 2) :
    ⟪liftWithCoordZero m r x, hadamardCol m c⟫_ℝ = r + ⟪x, hadamardProjVertex m c⟫_ℝ := by
  have hsplit : (∑ a : Fin m → ZMod 2, hadamardCol m c a * liftWithCoordZero m r x a) =
      hadamardCol m c 0 * liftWithCoordZero m r x 0 +
        ∑ a : PuncturedF2 m, hadamardCol m c a.1 * liftWithCoordZero m r x a.1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m → ZMod 2))]; congr 1
    refine Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_erase.mp ha).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun a _ ↦ ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩, Subtype.eta a a.2⟩)
      (fun _ _ ↦ rfl)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [hsplit, hadamardCol_apply_zero, liftWithCoordZero_apply_zero, one_mul]; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [liftWithCoordZero_apply_subtype, hadamardProjVertex_apply, hadamardCol_apply]

/-- Inner product between projected Hadamard vertices `hadamardProjVertex m c` and
`hadamardProjVertex m c'`. -/
theorem inner_hadamardProjVertex_eq (m : ℕ) (c c' : Fin m → ZMod 2) :
    ⟪hadamardProjVertex m c, hadamardProjVertex m c'⟫_ℝ =
      if c = c' then (2 ^ m : ℝ) - 1 else -1 := by
  have hcol : hadamardCol m c = liftWithCoordZero m 1 (hadamardProjVertex m c) := by
    rw [← liftWithCoordZero_projZero m (hadamardCol m c), hadamardCol_apply_zero,
      hadamardProjVertex_def]
  have h1 := inner_liftWithCoordZero_hadamardCol m 1 (hadamardProjVertex m c) c'
  rw [← hcol, inner_hadamardCol_eq] at h1; split_ifs at h1 ⊢ <;> linarith

private lemma vertexCoeff_liftWithCoordZero (m : ℕ) (r : ℝ)
    (x : EuclideanSpace ℝ (PuncturedF2 m)) (c : Fin m → ZMod 2) :
    vertexCoeff m (liftWithCoordZero m r x) c =
      (r + ⟪x, hadamardProjVertex m c⟫_ℝ) / (2 ^ m : ℝ) := by
  rw [vertexCoeff_def, inner_liftWithCoordZero_hadamardCol]

/-- Half-space intersection characterization of `d • hadamardProjPolytope m` (`0 ≤ d`). -/
theorem mem_smul_hadamardProjPolytope_iff {m : ℕ} {d : ℝ} (hd : 0 ≤ d)
    {x : EuclideanSpace ℝ (PuncturedF2 m)} :
    x ∈ d • hadamardProjPolytope m ↔
      ∀ c : Fin m → ZMod 2, -d ≤ ⟪x, hadamardProjVertex m c⟫_ℝ := by
  have himg : d • hadamardProjPolytope m = projZero m '' (d • hadamardPolytope m) := by
    rw [hadamardProjPolytope_def]; ext y; simp only [Set.mem_smul_set, Set.mem_image]
    exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hzy⟩ ↦ ⟨d • v, ⟨v, hv, rfl⟩, by rw [← hzy, map_smul]⟩,
      fun ⟨_, ⟨v, hv, rfl⟩, hwy⟩ ↦ ⟨projZero m v, ⟨v, hv, rfl⟩, by rw [← hwy, map_smul]⟩⟩
  have hlift :
      x ∈ d • hadamardProjPolytope m ↔ liftWithCoordZero m d x ∈ d • hadamardPolytope m := by
    rw [himg]; refine ⟨fun ⟨v, hv, hvx⟩ ↦ ?_,
      fun hv ↦ ⟨liftWithCoordZero m d x, hv, projZero_liftWithCoordZero m d x⟩⟩
    have hv0 := apply_zero_eq_of_mem_smul_hadamardPolytope hd hv
    have hEq : liftWithCoordZero m d x = v := by rw [← hvx, ← hv0, liftWithCoordZero_projZero]
    exact hEq ▸ hv
  rw [hlift, mem_smul_hadamardPolytope_iff hd]
  have hsum : ∑ c : Fin m → ZMod 2, vertexCoeff m (liftWithCoordZero m d x) c = d := by
    rw [sum_vertexCoeff_eq_apply_zero, liftWithCoordZero_apply_zero]
  simp only [hsum, and_true]; refine forall_congr' fun c ↦ ?_
  rw [vertexCoeff_liftWithCoordZero, le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ m : ℝ)), zero_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Half-space intersection characterization of `hadamardProjPolytope m`. -/
theorem mem_hadamardProjPolytope_iff {m : ℕ} {x : EuclideanSpace ℝ (PuncturedF2 m)} :
    x ∈ hadamardProjPolytope m ↔
      ∀ c : Fin m → ZMod 2, -1 ≤ ⟪x, hadamardProjVertex m c⟫_ℝ := by
  simpa using mem_smul_hadamardProjPolytope_iff (m := m) (d := (1 : ℝ)) zero_le_one (x := x)

/-- Set of integer lattice points in the `d`-th dilate of the projected Hadamard polytope
`P_0`. -/
@[nolint defsWithUnderscore]
def hadamardProjIntPoints (m d : ℕ) : Set (EuclideanSpace ℝ (PuncturedF2 m)) :=
  ((d : ℝ) • hadamardProjPolytope m) ∩ intLattice (PuncturedF2 m)

/-- Definitional unfolding of `hadamardProjIntPoints`. -/
theorem hadamardProjIntPoints_def (m d : ℕ) :
    hadamardProjIntPoints m d = ((d : ℝ) • hadamardProjPolytope m) ∩ intLattice (PuncturedF2 m) :=
  by rfl

/-- Membership characterization for `hadamardProjIntPoints`. -/
@[simp, grind =]
theorem mem_hadamardProjIntPoints_iff {m d : ℕ} {x : EuclideanSpace ℝ (PuncturedF2 m)} :
    x ∈ hadamardProjIntPoints m d ↔
      x ∈ (d : ℝ) • hadamardProjPolytope m ∧ x ∈ intLattice (PuncturedF2 m) := by exact Iff.rfl

private lemma image_projZero_hadamardIntPoints (m d : ℕ) :
    projZero m '' hadamardIntPoints m d = hadamardProjIntPoints m d := by
  ext x
  constructor
  · rintro ⟨_, ⟨⟨u, huP, rfl⟩, hvZ⟩, rfl⟩
    exact ⟨⟨projZero m u, ⟨u, huP, rfl⟩, map_smul (projZero m) (d : ℝ) u⟩, fun a ↦ hvZ a.1⟩
  · rintro ⟨hxP, hxZ⟩
    refine ⟨liftWithCoordZero m d x, ⟨?_, fun a ↦ ?_⟩, projZero_liftWithCoordZero m d x⟩
    · have hx' := (mem_smul_hadamardProjPolytope_iff (Nat.cast_nonneg d)).mp hxP
      refine (mem_smul_hadamardPolytope_iff (Nat.cast_nonneg d)).mpr ⟨fun c ↦ ?_, ?_⟩
      · rw [vertexCoeff_liftWithCoordZero]; exact div_nonneg (by linarith [hx' c]) (by positivity)
      · rw [sum_vertexCoeff_eq_apply_zero, liftWithCoordZero_apply_zero]
    · by_cases ha : a = 0
      · subst ha; exact ⟨(d : ℤ), by simp⟩
      · simpa [ha] using hxZ ⟨a, ha⟩

/-- There are only finitely many integer points in `(d : ℝ) • hadamardProjPolytope m`. -/
theorem finite_hadamardProjIntPoints (m d : ℕ) : (hadamardProjIntPoints m d).Finite := by
  rw [← image_projZero_hadamardIntPoints]; exact (finite_hadamardIntPoints m d).image (projZero m)

/-- Projection `projZero m` induces a bijection between integer points of `d P_Had` and `d P_0`,
so `hadamardIntCard m d = (hadamardProjIntPoints m d).ncard`. -/
theorem hadamardIntCard_eq_proj (m d : ℕ) :
    hadamardIntCard m d = (hadamardProjIntPoints m d).ncard := by
  rw [hadamardIntCard_def, ← image_projZero_hadamardIntPoints]
  refine (Set.InjOn.ncard_image fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_).symm
  have h10 := apply_zero_eq_of_mem_smul_hadamardPolytope (Nat.cast_nonneg d) hv₁.1
  have h20 := apply_zero_eq_of_mem_smul_hadamardPolytope (Nat.cast_nonneg d) hv₂.1
  ext a; by_cases ha : a = 0
  · subst ha; rw [h10, h20]
  · simpa using congrArg (fun x : EuclideanSpace ℝ (PuncturedF2 m) ↦ x ⟨a, ha⟩) hEq

end ProjectionZero

/-! ### Concrete non-vacuity and separation witnesses (`m = 0` and `m = 2`) -/

section ConcreteWitnesses

/-- At `m = 0`, the integer points of `d • hadamardPolytope 0` form the singleton `{d • 1}`. -/
theorem hadamardIntPoints_dim_zero (d : ℕ) :
    hadamardIntPoints 0 d = {WithLp.toLp 2 (fun _ : Fin 0 → ZMod 2 ↦ (d : ℝ))} := by
  ext v; refine ⟨fun hv ↦ ?_, ?_⟩
  · rw [Set.mem_singleton_iff]; ext a; rw [Subsingleton.elim a 0]
    exact apply_zero_eq_of_mem_smul_hadamardPolytope (Nat.cast_nonneg d) hv.1
  · rintro rfl
    have hcol : WithLp.toLp 2 (fun _ : Fin 0 → ZMod 2 ↦ (d : ℝ)) = (d : ℝ) • hadamardCol 0 0 := by
      ext a; simp
    rw [hcol]; exact ⟨Set.smul_mem_smul_set (hadamardCol_mem_hadamardPolytope 0 0),
      natSmul_hadamardCol_zero_mem_intLattice 0 d⟩

/-- At `m = 0`, `hadamardIntCard 0 d = 1` for every `d : ℕ`. -/
theorem hadamardIntCard_dim_zero (d : ℕ) : hadamardIntCard 0 d = 1 := by
  rw [hadamardIntCard_def, hadamardIntPoints_dim_zero, Set.ncard_singleton]

/-- At `m = 0`, the projected Hadamard polytope `P_0` is `{0}`. -/
theorem hadamardProjPolytope_dim_zero :
    hadamardProjPolytope 0 = {(0 : EuclideanSpace ℝ (PuncturedF2 0))} := by
  have hzero : ∀ x : EuclideanSpace ℝ (PuncturedF2 0), x = 0 := fun x ↦ by
    ext ⟨a, ha⟩; exact (ha (Subsingleton.elim a 0)).elim
  ext x; rw [Set.mem_singleton_iff, iff_true_intro (hzero x), iff_true]
  exact ⟨hadamardCol 0 0, hadamardCol_mem_hadamardPolytope 0 0,
    by rw [hzero (projZero 0 (hadamardCol 0 0)), hzero x]⟩

/-- The first standard basis vector `e_0` is an integer point in `hadamardPolytope m` for every
`m : ℕ` (corresponding to the uniform average of all `2^m` vertices). -/
theorem single_zero_mem_hadamardIntPoints (m : ℕ) :
    EuclideanSpace.single (0 : Fin m → ZMod 2) (1 : ℝ) ∈ hadamardIntPoints m 1 := by
  refine ⟨?_, fun a ↦ ?_⟩
  · rw [Nat.cast_one, one_smul, mem_hadamardPolytope_iff]
    have hcoeff : ∀ c : Fin m → ZMod 2,
        vertexCoeff m (EuclideanSpace.single (0 : Fin m → ZMod 2) (1 : ℝ)) c = (2 ^ m : ℝ)⁻¹ :=
      fun c ↦ by rw [vertexCoeff_def, EuclideanSpace.inner_single_left, conj_trivial, one_mul,
        hadamardCol_apply_zero, one_div]
    simp_rw [hcoeff]; exact ⟨fun _ ↦ by positivity, by simp [ZMod.card]⟩
  · by_cases ha : a = 0 <;> [exact ⟨1, by subst ha; simp⟩; exact ⟨0, by simp [ha]⟩]

/-- The origin `0` of `EuclideanSpace ℝ (PuncturedF2 m)` lies in `hadamardProjIntPoints m d` for
every `m d : ℕ`. -/
theorem zero_mem_hadamardProjIntPoints (m d : ℕ) :
    (0 : EuclideanSpace ℝ (PuncturedF2 m)) ∈ hadamardProjIntPoints m d :=
  ⟨(mem_smul_hadamardProjPolytope_iff (Nat.cast_nonneg d)).mpr fun _ ↦ by simp,
    zero_mem_intLattice _⟩

/-- At `m = 2`, the midpoint `(1 / 2) • (hadamardCol 2 0 + hadamardCol 2 ![0, 1])` is a
non-vertex integer point `(1, 1, 0, 0)` in `hadamardPolytope 2`. -/
theorem midpoint_two_mem_hadamardIntPoints :
    (1 / 2 : ℝ) • (hadamardCol 2 0 + hadamardCol 2 ![0, 1]) ∈ hadamardIntPoints 2 1 := by
  have hv_mem : (1 / 2 : ℝ) • (hadamardCol 2 0 + hadamardCol 2 ![0, 1]) ∈ hadamardPolytope 2 := by
    simpa [smul_add] using (convex_hadamardPolytope 2)
      (hadamardCol_mem_hadamardPolytope 2 0) (hadamardCol_mem_hadamardPolytope 2 ![0, 1])
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by simpa using hv_mem, fun a ↦ ?_⟩
  rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hadamardCol_apply, hadamardCol_apply,
    hadamardEntry_zero_right]
  rcases hadamardEntry_eq_one_or_neg_one a ![0, 1] with h | h
  · exact ⟨1, by rw [h]; norm_num⟩
  · exact ⟨0, by rw [h]; norm_num⟩

/-- Concrete non-vacuity witness at `m = 2`: `hadamardPolytope 2` contains at least `6` distinct
integer points (the four vertices, `e_0`, and `(1, 1, 0, 0)`). -/
theorem six_le_hadamardIntCard_two_one : 6 ≤ hadamardIntCard 2 1 := by
  classical
  let c₁ : Fin 2 → ZMod 2 := ![0, 1]
  let c₂ : Fin 2 → ZMod 2 := ![1, 0]
  let vmid : EuclideanSpace ℝ (Fin 2 → ZMod 2) := (1 / 2 : ℝ) • (hadamardCol 2 0 + hadamardCol 2 c₁)
  let e₀ : EuclideanSpace ℝ (Fin 2 → ZMod 2) := EuclideanSpace.single 0 1
  have hinj_col : Function.Injective (hadamardCol 2) := (linearIndependent_hadamardCol 2).injective
  have hdot11 : dotProduct c₁ c₁ = 1 := by simp [c₁, dotProduct, Fin.sum_univ_two]
  have hvmid_c₁ : vmid c₁ = 0 := by simp [vmid, hdot11]
  have hc_ne_vmid : ∀ c : Fin 2 → ZMod 2, hadamardCol 2 c ≠ vmid := fun c hEq ↦ by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 2 → ZMod 2) ↦ u c₁) hEq
    rw [hvmid_c₁, hadamardCol_apply] at h
    rcases hadamardEntry_eq_one_or_neg_one c₁ c with h1 | h1 <;> linarith
  have hc_ne_e₀ : ∀ c : Fin 2 → ZMod 2, hadamardCol 2 c ≠ e₀ := fun c hEq ↦ by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 2 → ZMod 2) ↦ u c₁) hEq
    have hc₁0 : c₁ ≠ 0 := fun h0 ↦ by have := congrFun h0 1; simp [c₁] at this
    have he0 : e₀ c₁ = 0 := by simp [e₀, hc₁0]
    rw [he0, hadamardCol_apply] at h
    rcases hadamardEntry_eq_one_or_neg_one c₁ c with h1 | h1 <;> linarith
  have hvmid_ne_e₀ : vmid ≠ e₀ := fun hEq ↦ by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 2 → ZMod 2) ↦ u c₂) hEq
    have hc₂0 : c₂ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [c₂] at this
    have hdot : dotProduct c₂ c₁ = 0 := by simp [c₂, c₁, dotProduct, Fin.sum_univ_two]
    have hv : vmid c₂ = 1 := by simp [vmid, hdot]; norm_num
    have he : e₀ c₂ = 0 := by simp [e₀, hc₂0]
    linarith
  let V : Finset (EuclideanSpace ℝ (Fin 2 → ZMod 2)) := Finset.univ.image (hadamardCol 2)
  let S : Finset (EuclideanSpace ℝ (Fin 2 → ZMod 2)) := insert e₀ (insert vmid V)
  have hV_card : V.card = 4 := by
    rw [Finset.card_image_of_injective _ hinj_col, Finset.card_univ]; simp [ZMod.card]
  have hvmid_not : vmid ∉ V := by
    simp only [V, Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hc_ne_vmid
  have he₀_not : e₀ ∉ insert vmid V := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, V, not_or,
      not_exists]
    exact ⟨hvmid_ne_e₀.symm, hc_ne_e₀⟩
  have hS_card : S.card = 6 := by
    simp only [S, Finset.card_insert_of_notMem he₀_not, Finset.card_insert_of_notMem hvmid_not,
      hV_card]
  have hS_sub : (S : Set (EuclideanSpace ℝ (Fin 2 → ZMod 2))) ⊆ hadamardIntPoints 2 1 :=
    fun u hu ↦ by
      simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range, V] at hu
      rcases hu with rfl | rfl | ⟨c, rfl⟩
      · exact single_zero_mem_hadamardIntPoints 2
      · exact midpoint_two_mem_hadamardIntPoints
      · exact ⟨by simpa using hadamardCol_mem_hadamardPolytope 2 c, hadamardCol_mem_intLattice 2 c⟩
  calc 6 = (S : Set (EuclideanSpace ℝ (Fin 2 → ZMod 2))).ncard := by
        rw [Set.ncard_coe_finset, hS_card]
    _ ≤ hadamardIntCard 2 1 := Set.ncard_le_ncard hS_sub (finite_hadamardIntPoints 2 1)

/-- Negative witness at `m = 2`: the all-`-1` vector in `EuclideanSpace ℝ (PuncturedF2 2)` is not
in `hadamardProjPolytope 2` (its inner product with `hadamardProjVertex 2 0` is `-3 < -1`). -/
theorem not_mem_hadamardProjPolytope_negOne_two :
    WithLp.toLp 2 (fun _ : PuncturedF2 2 ↦ (-1 : ℝ)) ∉ hadamardProjPolytope 2 := by
  intro hx; have h := (mem_hadamardProjPolytope_iff.mp hx) 0
  have hcard : Fintype.card (PuncturedF2 2) = 3 := by
    have := card_puncturedF2_add_one 2
    have : Fintype.card (Fin 2 → ZMod 2) = 4 := by simp [ZMod.card]
    omega
  have hinner : ⟪WithLp.toLp 2 (fun _ : PuncturedF2 2 ↦ (-1 : ℝ)),
      hadamardProjVertex 2 0⟫_ℝ = -3 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hadamardProjVertex_apply,
      hadamardEntry_zero_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard]; norm_num
  linarith

/-- Negative witness at `m = 2`: `-(hadamardCol 2 0) ∉ hadamardPolytope 2` since its `0`-th
coordinate is `-1 ≠ 1`. -/
theorem not_mem_hadamardPolytope_neg_col_zero : -(hadamardCol 2 0) ∉ hadamardPolytope 2 := by
  intro hv
  have hv1 : -(hadamardCol 2 0) ∈ (1 : ℝ) • hadamardPolytope 2 := by simpa using hv
  have h0 := apply_zero_eq_of_mem_smul_hadamardPolytope zero_le_one hv1
  norm_num [hadamardCol_apply_zero] at h0

end ConcreteWitnesses

end Papers.arxiv_2510_16481
