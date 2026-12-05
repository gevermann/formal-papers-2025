module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen-Thi Dang, Nihar Gargava, Jialun Li,
   "Density of shapes of periodic tori in the cubic case", arXiv:2502.12754,
   https://arxiv.org/abs/2502.12754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12754.CubicOrders

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Simplest Cubic Family and Unit Generators Above Threshold

Under standard Lean axioms, this module formalizes Section 3 (`\label{ss:cubic-field}`, lines
449–695) and the positive-unit generation of Section 5.4 (lines 1320–1321) of Nguyen-Thi Dang,
Nihar Gargava, and Jialun Li, *Density of shapes of periodic tori in the cubic case*
(`arXiv:2502.12754`): `dukePoly`, `DukeField`, `dukeRoot`, `dukeOrder`, `dukeEmbeddings` and
Lemma 3.1 (`duke_roots_bounds`), canonical units `dukeUnit1`/`2`/`3`, Lemma 3.2
(`duke_units_regulator_approx`), Lemma 3.3 (`duke_discriminant_approx`), `dukeThreshold`,
Proposition 3.4 (`duke_units_generated_above_threshold`), and positive-unit characterization
(`duke_totallyPosOrderUnits_generated_above_threshold`).

## Formalization Notes

- In `arXiv:2502.12754`, Section 3 (line 591), $\det\begin{smallmatrix} y_1 + y_2 & y_1 \\ y_1 &
  y_1 + y_3 \end{smallmatrix}$ is printed as $y_1 y_2 + y_2 y_3 + y_2 y_3$; later displays
  (L643–667) use the true value $y_1 y_2 + y_2 y_3 + y_3 y_1$ (`duke_leading_det_eq`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_12754

open Dynamics Filter Function Matrix MeasureTheory Module NumberField
open NumberField.InfinitePlace NumberField.Units Polynomial Set Topology
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped MatrixGroups NumberField UpperHalfPlane

/-! ### 1. Simplest cubic polynomial $f_{a_1, a_2}(X) = X(X - a_1)(X - a_2) - 1$ -/

/-- The cubic polynomial $f_{a_1, a_2}(X) = X(X - a_1)(X - a_2) - 1 \in \mathbb{Z}[X]$
(Equation `eq:duke_poly`, Section 3). -/
def dukePoly (a₁ a₂ : ℤ) : ℤ[X] := X * (X - C a₁) * (X - C a₂) - 1

theorem dukePoly_def (a₁ a₂ : ℤ) : dukePoly a₁ a₂ = X * (X - C a₁) * (X - C a₂) - 1 := by
  rw [dukePoly]
theorem dukePoly_eq_expand (a₁ a₂ : ℤ) :
    dukePoly a₁ a₂ = X ^ 3 - C (a₁ + a₂) * X ^ 2 + C (a₁ * a₂) * X - 1 := by
  rw [dukePoly_def, map_add, map_mul]; ring
@[simp, grind =] theorem aeval_dukePoly {R : Type*} [CommRing R] (a₁ a₂ : ℤ) (x : R) :
    aeval x (dukePoly a₁ a₂) = x * (x - (a₁ : R)) * (x - (a₂ : R)) - 1 := by rw [dukePoly_def]; simp
@[simp, grind =] theorem eval_dukePoly (a₁ a₂ m : ℤ) :
    (dukePoly a₁ a₂).eval m = m * (m - a₁) * (m - a₂) - 1 := by rw [dukePoly_def]; simp
theorem monic_dukePoly (a₁ a₂ : ℤ) : (dukePoly a₁ a₂).Monic := by
  rw [dukePoly_eq_expand]; monicity!
@[simp, grind =] theorem natDegree_dukePoly (a₁ a₂ : ℤ) : (dukePoly a₁ a₂).natDegree = 3 := by
  rw [dukePoly_eq_expand]; compute_degree!

/-- For $3 \le a_1$, $f_{a_1, a_2}(X)$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_dukePoly_rat {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) :
    Irreducible ((dukePoly a₁ a₂).map (Int.castRingHom ℚ)) := by
  simpa using Monic.irreducible_map_of_natDegree_eq_three (K := ℚ)
    (monic_dukePoly a₁ a₂) (natDegree_dukePoly a₁ a₂) fun m hm ↦ by
      rw [eval_dukePoly] at hm
      have := Int.eq_one_or_neg_one_of_mul_eq_one (show m * ((m - a₁) * (m - a₂)) = 1 by linarith)
      have := Int.eq_one_or_neg_one_of_mul_eq_one (show (m - a₁) * (m * (m - a₂)) = 1 by linarith)
      omega

private lemma exists_real_roots_dukePoly {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    ∃ r₀ r₁ r₂ : ℝ, (0 < r₀ ∧ r₀ < 1) ∧ ((a₁ : ℝ) - 1 < r₁ ∧ r₁ < (a₁ : ℝ)) ∧
      ((a₂ : ℝ) < r₂ ∧ r₂ < (a₂ : ℝ) + 1) ∧ aeval r₀ (dukePoly a₁ a₂) = 0 ∧
      aeval r₁ (dukePoly a₁ a₂) = 0 ∧ aeval r₂ (dukePoly a₁ a₂) = 0 := by
  let f : ℝ → ℝ := fun x ↦ x * (x - (a₁ : ℝ)) * (x - (a₂ : ℝ)) - 1
  have hf : ContinuousOn f Set.univ := (by fun_prop : Continuous f).continuousOn
  have : (3 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
  have : (a₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast ha₁₂
  obtain ⟨r₀, hr₀, he0⟩ := intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1) (hf.mono (by simp))
    (⟨by dsimp [f]; norm_num, by dsimp [f]; nlinarith⟩ : (0 : ℝ) ∈ Set.Ioo (f 0) (f 1))
  obtain ⟨r₁, hr₁, he1⟩ := intermediate_value_Ioo' (by linarith : (a₁ : ℝ) - 1 ≤ a₁)
    (hf.mono (by simp))
    (⟨by dsimp [f]; norm_num, by dsimp [f]; nlinarith⟩ : (0 : ℝ) ∈ Set.Ioo (f a₁) (f (a₁ - 1)))
  obtain ⟨r₂, hr₂, he2⟩ := intermediate_value_Ioo (by linarith : (a₂ : ℝ) ≤ a₂ + 1)
    (hf.mono (by simp))
    (⟨by dsimp [f]; norm_num, by dsimp [f]; nlinarith⟩ : (0 : ℝ) ∈ Set.Ioo (f a₂) (f (a₂ + 1)))
  exact ⟨r₀, r₁, r₂, hr₀, hr₁, hr₂, by simpa [f] using he0, by simpa [f] using he1,
    by simpa [f] using he2⟩

private lemma aeval_dukePoly_eq_prod_roots {R : Type*} [CommRing R] [Algebra ℝ R]
    {a₁ a₂ : ℤ} {r₀ r₁ r₂ : ℝ} (h01 : r₀ < r₁) (h12 : r₁ < r₂) (hr₀ : aeval r₀ (dukePoly a₁ a₂) = 0)
    (hr₁ : aeval r₁ (dukePoly a₁ a₂) = 0) (hr₂ : aeval r₂ (dukePoly a₁ a₂) = 0) (x : R) :
    aeval x (dukePoly a₁ a₂) =
      (x - algebraMap ℝ R r₀) * (x - algebraMap ℝ R r₁) * (x - algebraMap ℝ R r₂) := by
  rw [aeval_dukePoly] at hr₀ hr₁ hr₂ ⊢
  let d₂ := -((a₁ : ℝ) + a₂) + (r₀ + r₁ + r₂)
  let d₁ := (a₁ : ℝ) * a₂ - (r₀ * r₁ + r₀ * r₂ + r₁ * r₂)
  have hs01 : d₂ * (r₁ + r₀) + d₁ = 0 := (mul_eq_zero.mp (show (r₁ - r₀) * (d₂ * (r₁ + r₀) + d₁)
    = 0 by dsimp [d₂, d₁]; linear_combination hr₁ - hr₀)).resolve_left (sub_ne_zero.mpr h01.ne')
  have hs12 : d₂ * (r₂ + r₁) + d₁ = 0 := (mul_eq_zero.mp (show (r₂ - r₁) * (d₂ * (r₂ + r₁) + d₁)
    = 0 by dsimp [d₂, d₁]; linear_combination hr₂ - hr₁)).resolve_left (sub_ne_zero.mpr h12.ne')
  have hd₂ : d₂ = 0 := (mul_eq_zero.mp (show d₂ * (r₂ - r₀) = 0 by
    linear_combination hs12 - hs01)).resolve_right (sub_ne_zero.mpr (h01.trans h12).ne')
  have hc1R : (a₁ : ℝ) + a₂ = r₀ + r₁ + r₂ := by dsimp [d₂] at hd₂; linarith
  have hc2R : (a₁ : ℝ) * a₂ = r₀ * r₁ + r₀ * r₂ + r₁ * r₂ := by
    have : d₁ = 0 := by linear_combination hs01 - (r₁ + r₀) * hd₂
    dsimp [d₁] at this; linarith
  have hc1 := congrArg (algebraMap ℝ R) hc1R; have hc2 := congrArg (algebraMap ℝ R) hc2R
  have hc3 := congrArg (algebraMap ℝ R)
    (show r₀ * r₁ * r₂ = 1 by linear_combination hr₀ + r₀ ^ 2 * hc1R - r₀ * hc2R)
  simp only [map_add, map_mul, map_intCast, map_one] at hc1 hc2 hc3
  linear_combination -x ^ 2 * hc1 + x * hc2 + hc3

/-! ### 2. Cubic field $K^{(a_1, a_2)}$, order $\mathcal{O}^{(a_1, a_2)}$, and embeddings -/

/-- The cubic number field $K^{(a_1, a_2)} = \mathbb{Q}[X] / (f_{a_1, a_2}(X))$ for
$3 \le a_1 < a_2$ (Section 3, line 457). -/
def DukeField (a₁ a₂ : ℤ) (_ha₁ : 3 ≤ a₁) (_ha₁₂ : a₁ < a₂) : Type :=
  AdjoinRoot ((dukePoly a₁ a₂).map (Int.castRingHom ℚ))

instance instFieldDukeField (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    Field (DukeField a₁ a₂ ha₁ ha₁₂) :=
  let _ : Fact (Irreducible ((dukePoly a₁ a₂).map (Int.castRingHom ℚ))) :=
    ⟨irreducible_dukePoly_rat ha₁⟩
  inferInstanceAs (Field (AdjoinRoot ((dukePoly a₁ a₂).map (Int.castRingHom ℚ))))
instance instCharZeroDukeField (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    CharZero (DukeField a₁ a₂ ha₁ ha₁₂) :=
  let _ : Fact (Irreducible ((dukePoly a₁ a₂).map (Int.castRingHom ℚ))) :=
    ⟨irreducible_dukePoly_rat ha₁⟩
  inferInstanceAs (CharZero (AdjoinRoot ((dukePoly a₁ a₂).map (Int.castRingHom ℚ))))
private def dukeFieldAlgEquiv (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    AdjoinRoot ((dukePoly a₁ a₂).map (Int.castRingHom ℚ)) ≃ₐ[ℚ] DukeField a₁ a₂ ha₁ ha₁₂ :=
  let _ : Fact (Irreducible ((dukePoly a₁ a₂).map (Int.castRingHom ℚ))) :=
    ⟨irreducible_dukePoly_rat ha₁⟩
  { RingEquiv.refl _ with commutes' := fun q ↦ RingHom.congr_fun rfl q }

@[simp] theorem finrank_dukeField (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    Module.finrank ℚ (DukeField a₁ a₂ ha₁ ha₁₂) = 3 := by
  have hf := (irreducible_dukePoly_rat (a₂ := a₂) ha₁).ne_zero
  rw [← (dukeFieldAlgEquiv a₁ a₂ ha₁ ha₁₂).toLinearEquiv.finrank_eq,
    (AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim,
    (monic_dukePoly a₁ a₂).natDegree_map, natDegree_dukePoly]
instance instNumberFieldDukeField (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    NumberField (DukeField a₁ a₂ ha₁ ha₁₂) :=
  have : Module.Finite ℚ (AdjoinRoot ((dukePoly a₁ a₂).map (Int.castRingHom ℚ))) :=
    (AdjoinRoot.powerBasis (irreducible_dukePoly_rat ha₁).ne_zero).finite
  have : FiniteDimensional ℚ (DukeField a₁ a₂ ha₁ ha₁₂) :=
    Module.Finite.equiv (dukeFieldAlgEquiv a₁ a₂ ha₁ ha₁₂).toLinearEquiv
  ⟨⟩

/-- The distinguished generator $\alpha \in K^{(a_1, a_2)}$ satisfying
$f_{a_1, a_2}(\alpha) = 0$. -/
def dukeRoot (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) : DukeField a₁ a₂ ha₁ ha₁₂ :=
  dukeFieldAlgEquiv a₁ a₂ ha₁ ha₁₂ (AdjoinRoot.root ((dukePoly a₁ a₂).map (Int.castRingHom ℚ)))
theorem dukeRoot_mul_eq_one (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    let α := dukeRoot a₁ a₂ ha₁ ha₁₂
    α * (α - (a₁ : DukeField a₁ a₂ ha₁ ha₁₂)) * (α - (a₂ : DukeField a₁ a₂ ha₁ ha₁₂)) = 1 := by
  have h1 : aeval (dukeRoot a₁ a₂ ha₁ ha₁₂) ((dukePoly a₁ a₂).map (algebraMap ℤ ℚ)) = 0 := by
    rw [dukeRoot, Polynomial.aeval_algHom_apply]; simp [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rwa [Polynomial.aeval_map_algebraMap, aeval_dukePoly, sub_eq_zero] at h1
theorem aeval_dukeRoot (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    aeval (dukeRoot a₁ a₂ ha₁ ha₁₂) (dukePoly a₁ a₂) = 0 := by
  rw [aeval_dukePoly, dukeRoot_mul_eq_one, sub_self]
theorem isIntegral_dukeRoot (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    IsIntegral ℤ (dukeRoot a₁ a₂ ha₁ ha₁₂) :=
  ⟨dukePoly a₁ a₂, monic_dukePoly a₁ a₂, aeval_dukeRoot a₁ a₂ ha₁ ha₁₂⟩
theorem adjoin_rat_dukeRoot (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    Algebra.adjoin ℚ ({dukeRoot a₁ a₂ ha₁ ha₁₂} : Set (DukeField a₁ a₂ ha₁ ha₁₂)) = ⊤ := by
  let e := dukeFieldAlgEquiv a₁ a₂ ha₁ ha₁₂
  let pb := AdjoinRoot.powerBasis (irreducible_dukePoly_rat (a₂ := a₂) ha₁).ne_zero
  rw [eq_top_iff]; intro x _
  have himg : e (e.symm x) ∈ (Algebra.adjoin ℚ ({pb.gen} : Set _)).map e.toAlgHom :=
    Subalgebra.mem_map.mpr ⟨e.symm x, by rw [pb.adjoin_gen_eq_top]; trivial, rfl⟩
  rwa [e.apply_symm_apply, AlgHom.map_adjoin, Set.image_singleton,
    AdjoinRoot.powerBasis_gen] at himg
private lemma aeval_ringHom_dukeRoot {R : Type*} [CommRing R]
    {a₁ a₂ : ℤ} {ha₁ : 3 ≤ a₁} {ha₁₂ : a₁ < a₂} (φ : DukeField a₁ a₂ ha₁ ha₁₂ →+* R) :
    aeval (φ (dukeRoot a₁ a₂ ha₁ ha₁₂)) (dukePoly a₁ a₂) = 0 := by
  have h1 := congrArg φ (dukeRoot_mul_eq_one a₁ a₂ ha₁ ha₁₂)
  simp only [map_mul, map_sub, map_intCast, map_one] at h1; rw [aeval_dukePoly, h1, sub_self]

instance instIsTotallyRealDukeField (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    IsTotallyReal (DukeField a₁ a₂ ha₁ ha₁₂) where
  isReal w := by
    obtain ⟨r₀, r₁, r₂, _, _, _, he0, he1, he2⟩ := exists_real_roots_dukePoly ha₁ ha₁₂
    have : (3 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
    have : (a₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast ha₁₂
    let φ : DukeField a₁ a₂ ha₁ ha₁₂ →+* ℂ := InfinitePlace.embedding w
    have hz := aeval_ringHom_dukeRoot φ
    rw [aeval_dukePoly_eq_prod_roots (R := ℂ) (by linarith) (by linarith) he0 he1 he2] at hz
    have hreal : starRingEnd ℂ (φ (dukeRoot a₁ a₂ ha₁ ha₁₂)) = φ (dukeRoot a₁ a₂ ha₁ ha₁₂) := by
      rcases mul_eq_zero.mp hz with h01z | h2z
      · rcases mul_eq_zero.mp h01z with h0z | h1z <;>
          [rw [sub_eq_zero.mp h0z]; rw [sub_eq_zero.mp h1z]] <;> exact Complex.conj_ofReal _
      · rw [sub_eq_zero.mp h2z]; exact Complex.conj_ofReal r₂
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]; ext x
    exact AlgHom.congr_fun (AlgHom.ext_of_adjoin_eq_top (adjoin_rat_dukeRoot a₁ a₂ ha₁ ha₁₂)
      (φ₁ := (ComplexEmbedding.conjugate φ).toRatAlgHom) (φ₂ := φ.toRatAlgHom)
      fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact hreal) x

/-- The monogenic cubic order $\mathcal{O}^{(a_1, a_2)} = \mathbb{Z}[\alpha]$ in $K^{(a_1, a_2)}$
(Section 3, line 457 & Equation `eq:denote_order_a_1a_2`, line 681). -/
def dukeOrder (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    NumberFieldOrder (DukeField a₁ a₂ ha₁ ha₁₂) :=
  monogenicOrder (dukeRoot a₁ a₂ ha₁ ha₁₂)
    (isIntegral_dukeRoot a₁ a₂ ha₁ ha₁₂) (adjoin_rat_dukeRoot a₁ a₂ ha₁ ha₁₂)
@[simp] theorem dukeOrder_toSubalgebra (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra =
      Algebra.adjoin ℤ ({dukeRoot a₁ a₂ ha₁ ha₁₂} : Set (DukeField a₁ a₂ ha₁ ha₁₂)) := by
  rw [dukeOrder, monogenicOrder_toSubalgebra]
theorem dukeRoot_mem_dukeOrder (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    dukeRoot a₁ a₂ ha₁ ha₁₂ ∈ (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra := by
  rw [dukeOrder_toSubalgebra]; exact Algebra.self_mem_adjoin_singleton ℤ _
private def dukeOrderLiftHom (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    AdjoinRoot (dukePoly a₁ a₂) →+* (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra :=
  AdjoinRoot.lift (algebraMap ℤ _) ⟨dukeRoot a₁ a₂ ha₁ ha₁₂, dukeRoot_mem_dukeOrder a₁ a₂ ha₁ ha₁₂⟩
    (by rw [← aeval_def, aeval_dukePoly]; apply Subtype.ext
        simpa [sub_eq_zero] using dukeRoot_mul_eq_one a₁ a₂ ha₁ ha₁₂)

/-- Ring isomorphism $\mathbb{Z}[X] / (f_{a_1, a_2}(X)) \simeq+* \mathcal{O}^{(a_1, a_2)}$
(Equation `eq:denote_order_a_1a_2`, line 681). -/
def dukeOrderEquivAdjoinRoot (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    AdjoinRoot (dukePoly a₁ a₂) ≃+* (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra :=
  let ψ := dukeOrderLiftHom a₁ a₂ ha₁ ha₁₂
  have hψ (P : ℤ[X]) : (ψ (AdjoinRoot.mk (dukePoly a₁ a₂) P) : DukeField a₁ a₂ ha₁ ha₁₂) =
      aeval (dukeRoot a₁ a₂ ha₁ ha₁₂) P := by
    simp only [ψ, dukeOrderLiftHom, AdjoinRoot.lift_mk]; rw [← aeval_def]
    exact (Polynomial.aeval_algHom_apply (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra.val _ P).symm
  RingEquiv.ofBijective ψ ⟨by
    rw [injective_iff_map_eq_zero]; intro z hz; obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective z
    have hmin : minpoly ℚ (dukeRoot a₁ a₂ ha₁ ha₁₂) = (dukePoly a₁ a₂).map (algebraMap ℤ ℚ) :=
      (minpoly.eq_of_irreducible_of_monic (by simpa using irreducible_dukePoly_rat ha₁)
        (by rw [Polynomial.aeval_map_algebraMap, aeval_dukeRoot])
        ((monic_dukePoly a₁ a₂).map _)).symm
    exact AdjoinRoot.mk_eq_zero.mpr <|
      (Polynomial.modByMonic_eq_zero_iff_dvd (monic_dukePoly a₁ a₂)).mp <|
        Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int <| by
          rw [Polynomial.map_zero, Polynomial.map_modByMonic _ (monic_dukePoly a₁ a₂)]
          exact (Polynomial.modByMonic_eq_zero_iff_dvd ((monic_dukePoly a₁ a₂).map _)).mpr
            (hmin ▸ minpoly.dvd ℚ _ (by rw [Polynomial.aeval_map_algebraMap, ← hψ,
              congrArg Subtype.val hz, ZeroMemClass.coe_zero])),
  fun y ↦ by
    have hy : (y : DukeField a₁ a₂ ha₁ ha₁₂) ∈
        (aeval (dukeRoot a₁ a₂ ha₁ ha₁₂) : ℤ[X] →ₐ[ℤ] DukeField a₁ a₂ ha₁ ha₁₂).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval, ← dukeOrder_toSubalgebra]; exact y.2
    obtain ⟨P, hP⟩ := RingHom.mem_rangeS.mp hy
    exact ⟨AdjoinRoot.mk (dukePoly a₁ a₂) P, Subtype.ext ((hψ P).trans hP)⟩⟩
@[simp] theorem dukeOrderEquivAdjoinRoot_root (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    ((dukeOrderEquivAdjoinRoot a₁ a₂ ha₁ ha₁₂
        (AdjoinRoot.root (dukePoly a₁ a₂)) : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) :
        DukeField a₁ a₂ ha₁ ha₁₂) = dukeRoot a₁ a₂ ha₁ ha₁₂ := by
  change ((dukeOrderLiftHom a₁ a₂ ha₁ ha₁₂ (AdjoinRoot.root (dukePoly a₁ a₂)) :
    (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) = _
  rw [dukeOrderLiftHom, AdjoinRoot.lift_root]

private def dukeRootsTuple (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) : Fin 3 → ℝ :=
  let h := exists_real_roots_dukePoly ha₁ ha₁₂
  ![h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose]
private lemma dukeRootsTuple_spec {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    let r := dukeRootsTuple a₁ a₂ ha₁ ha₁₂
    (0 < r 0 ∧ r 0 < 1) ∧ ((a₁ : ℝ) - 1 < r 1 ∧ r 1 < (a₁ : ℝ)) ∧
      ((a₂ : ℝ) < r 2 ∧ r 2 < (a₂ : ℝ) + 1) ∧ (∀ i, aeval (r i) (dukePoly a₁ a₂) = 0) := by
  set hs := (exists_real_roots_dukePoly ha₁ ha₁₂).choose_spec.choose_spec.choose_spec
  exact ⟨hs.1, hs.2.1, hs.2.2.1, fun i ↦ by fin_cases i <;> [exact hs.2.2.2.1;
    exact hs.2.2.2.2.1; exact hs.2.2.2.2.2]⟩
private def dukeEmbeddingsFun (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    Fin 3 → (DukeField a₁ a₂ ha₁ ha₁₂ →+* ℝ) := fun i ↦
  (AdjoinRoot.lift (algebraMap ℚ ℝ) (dukeRootsTuple a₁ a₂ ha₁ ha₁₂ i) (by
    rw [Polynomial.eval₂_map, show (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ
      from rfl, ← aeval_def, (dukeRootsTuple_spec ha₁ ha₁₂).2.2.2 i])).comp
    (dukeFieldAlgEquiv a₁ a₂ ha₁ ha₁₂).symm.toAlgHom.toRingHom
private lemma dukeEmbeddingsFun_bijective (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    Function.Bijective (dukeEmbeddingsFun a₁ a₂ ha₁ ha₁₂) := by
  obtain ⟨hr0, hr1, hr2, hrt⟩ := dukeRootsTuple_spec ha₁ ha₁₂
  have : (3 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
  have : (a₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast ha₁₂
  set r := dukeRootsTuple a₁ a₂ ha₁ ha₁₂
  refine ⟨fun i j hij ↦ ?_, fun τ ↦ ?_⟩
  · have he : r i = r j := by
      simpa [dukeEmbeddingsFun, dukeRoot, r] using
        RingHom.congr_fun hij (dukeRoot a₁ a₂ ha₁ ha₁₂)
    fin_cases i <;> fin_cases j <;> simp at he ⊢ <;> linarith
  · have hτα := aeval_ringHom_dukeRoot τ
    rw [aeval_dukePoly_eq_prod_roots (by linarith) (by linarith) (hrt 0) (hrt 1) (hrt 2)] at hτα
    have hext (i : Fin 3) (hi : τ (dukeRoot a₁ a₂ ha₁ ha₁₂) = r i) :
        dukeEmbeddingsFun a₁ a₂ ha₁ ha₁₂ i = τ :=
      RingHom.ext fun x ↦ AlgHom.congr_fun
        (AlgHom.ext_of_adjoin_eq_top (adjoin_rat_dukeRoot a₁ a₂ ha₁ ha₁₂)
          (φ₁ := (dukeEmbeddingsFun a₁ a₂ ha₁ ha₁₂ i).toRatAlgHom) (φ₂ := τ.toRatAlgHom)
          fun y hy ↦ by
            rw [Set.mem_singleton_iff.mp hy]
            simpa [dukeEmbeddingsFun, dukeRoot, r] using hi.symm) x
    rcases mul_eq_zero.mp hτα with h01x | h2x
    · rcases mul_eq_zero.mp h01x with h0x | h1x <;>
        [exact ⟨0, hext 0 (sub_eq_zero.mp h0x)⟩; exact ⟨1, hext 1 (sub_eq_zero.mp h1x)⟩]
    · exact ⟨2, hext 2 (sub_eq_zero.mp h2x)⟩

/-- The three real embeddings $\sigma_0, \sigma_1, \sigma_2 : K^{(a_1, a_2)} \hookrightarrow
\mathbb{R}$ ordered by $\sigma_0(\alpha) < \sigma_1(\alpha) < \sigma_2(\alpha)$ (Lemma 3.1). -/
def dukeEmbeddings (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    Fin 3 ≃ (DukeField a₁ a₂ ha₁ ha₁₂ →+* ℝ) :=
  Equiv.ofBijective (dukeEmbeddingsFun a₁ a₂ ha₁ ha₁₂) (dukeEmbeddingsFun_bijective a₁ a₂ ha₁ ha₁₂)

/-- **Lemma 3.1** (`le:control_the_roots`): for $3 \le a_1 < a_2$, the three real conjugates
$\sigma_0(\alpha) < \sigma_1(\alpha) < \sigma_2(\alpha)$ of $\alpha$ satisfy
$0 < \sigma_0(\alpha) < 1$, $a_1 - 1 < \sigma_1(\alpha) < a_1$, and
$a_2 < \sigma_2(\alpha) < a_2 + 1$. -/
theorem duke_roots_bounds {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
    let α := dukeRoot a₁ a₂ ha₁ ha₁₂
    (0 < σ 0 α ∧ σ 0 α < 1) ∧ ((a₁ : ℝ) - 1 < σ 1 α ∧ σ 1 α < (a₁ : ℝ)) ∧
      ((a₂ : ℝ) < σ 2 α ∧ σ 2 α < (a₂ : ℝ) + 1) ∧ (σ 0 α < σ 1 α ∧ σ 1 α < σ 2 α) := by
  obtain ⟨hr0, hr1, hr2, _⟩ := dukeRootsTuple_spec ha₁ ha₁₂
  have : (3 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
  have : (a₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast ha₁₂
  have hval (i : Fin 3) : dukeEmbeddings a₁ a₂ ha₁ ha₁₂ i (dukeRoot a₁ a₂ ha₁ ha₁₂) =
      dukeRootsTuple a₁ a₂ ha₁ ha₁₂ i := by simp [dukeEmbeddings, dukeEmbeddingsFun, dukeRoot]
  dsimp only; simp_rw [hval]
  exact ⟨hr0, hr1, hr2, by linarith [hr0.2, hr1.1], by linarith [hr1.2, hr2.1]⟩

/-! ### 3. Canonical units $b_1, b_2, b_3$, Lemma 3.2 (regulator), and Lemma 3.3 (discriminant) -/

private lemma dukeOrder_units_mul_aux (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    let O := (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra
    let αO : O := ⟨dukeRoot a₁ a₂ ha₁ ha₁₂, dukeRoot_mem_dukeOrder a₁ a₂ ha₁ ha₁₂⟩
    αO * (αO - (a₁ : O)) * (αO - (a₂ : O)) = 1 :=
  Subtype.ext (by simpa using dukeRoot_mul_eq_one a₁ a₂ ha₁ ha₁₂)

/-- First canonical unit $b_1 = \alpha \in (\mathcal{O}^{(a_1, a_2)})^\times$ (line 480). -/
def dukeUnit1 (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ :=
  let O := (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra
  let αO : O := ⟨dukeRoot a₁ a₂ ha₁ ha₁₂, dukeRoot_mem_dukeOrder a₁ a₂ ha₁ ha₁₂⟩
  have hm := dukeOrder_units_mul_aux a₁ a₂ ha₁ ha₁₂
  ⟨αO, (αO - (a₁ : O)) * (αO - (a₂ : O)), by linear_combination hm, by linear_combination hm⟩
/-- Second canonical unit $b_2 = \alpha - a_1 \in (\mathcal{O}^{(a_1, a_2)})^\times$ (line 480). -/
def dukeUnit2 (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ :=
  let O := (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra
  let αO : O := ⟨dukeRoot a₁ a₂ ha₁ ha₁₂, dukeRoot_mem_dukeOrder a₁ a₂ ha₁ ha₁₂⟩
  have hm := dukeOrder_units_mul_aux a₁ a₂ ha₁ ha₁₂
  ⟨αO - (a₁ : O), αO * (αO - (a₂ : O)), by linear_combination hm, by linear_combination hm⟩
/-- Third canonical unit $b_3 = \alpha - a_2 \in (\mathcal{O}^{(a_1, a_2)})^\times$ (line 480). -/
def dukeUnit3 (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ :=
  let O := (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra
  let αO : O := ⟨dukeRoot a₁ a₂ ha₁ ha₁₂, dukeRoot_mem_dukeOrder a₁ a₂ ha₁ ha₁₂⟩
  have hm := dukeOrder_units_mul_aux a₁ a₂ ha₁ ha₁₂
  ⟨αO - (a₂ : O), αO * (αO - (a₁ : O)), by linear_combination hm, by linear_combination hm⟩
@[simp] theorem dukeUnit1_coe (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    ((dukeUnit1 a₁ a₂ ha₁ ha₁₂ : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) :
      DukeField a₁ a₂ ha₁ ha₁₂) = dukeRoot a₁ a₂ ha₁ ha₁₂ := by rw [dukeUnit1]
@[simp] theorem dukeUnit2_coe (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    ((dukeUnit2 a₁ a₂ ha₁ ha₁₂ : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) :
      DukeField a₁ a₂ ha₁ ha₁₂) =
      dukeRoot a₁ a₂ ha₁ ha₁₂ - (a₁ : DukeField a₁ a₂ ha₁ ha₁₂) := by rw [dukeUnit2]; rfl
@[simp] theorem dukeUnit3_coe (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    ((dukeUnit3 a₁ a₂ ha₁ ha₁₂ : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) :
      DukeField a₁ a₂ ha₁ ha₁₂) =
      dukeRoot a₁ a₂ ha₁ ha₁₂ - (a₂ : DukeField a₁ a₂ ha₁ ha₁₂) := by rw [dukeUnit3]; rfl
@[simp] theorem dukeUnits_mul_eq_one (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    dukeUnit1 a₁ a₂ ha₁ ha₁₂ * dukeUnit2 a₁ a₂ ha₁ ha₁₂ * dukeUnit3 a₁ a₂ ha₁ ha₁₂ = 1 := by
  ext; simpa using dukeRoot_mul_eq_one a₁ a₂ ha₁ ha₁₂
theorem dukeUnit3_eq_inv_mul (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    dukeUnit3 a₁ a₂ ha₁ ha₁₂ = (dukeUnit1 a₁ a₂ ha₁ ha₁₂ * dukeUnit2 a₁ a₂ ha₁ ha₁₂)⁻¹ :=
  eq_inv_of_mul_eq_one_right (dukeUnits_mul_eq_one a₁ a₂ ha₁ ha₁₂)

/-- Subgroup identity $\langle \alpha, \alpha - a_1, \alpha - a_2 \rangle =
\langle \alpha, \alpha - a_1 \rangle$ (line 515). -/
theorem closure_dukeUnits_eq (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    Subgroup.closure
      {dukeUnit1 a₁ a₂ ha₁ ha₁₂, dukeUnit2 a₁ a₂ ha₁ ha₁₂, dukeUnit3 a₁ a₂ ha₁ ha₁₂} =
    Subgroup.closure {dukeUnit1 a₁ a₂ ha₁ ha₁₂, dukeUnit2 a₁ a₂ ha₁ ha₁₂} := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono fun u hu ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢; tauto)
  rintro u (rfl | rfl | rfl) <;> [exact Subgroup.subset_closure (by simp);
    exact Subgroup.subset_closure (by simp);
    exact dukeUnit3_eq_inv_mul a₁ a₂ ha₁ ha₁₂ ▸
      inv_mem (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))]

theorem dukeUnit1_embed_pos {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (i : Fin 3) :
    0 < dukeEmbeddings a₁ a₂ ha₁ ha₁₂ i
      ((dukeUnit1 a₁ a₂ ha₁ ha₁₂ : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) :
        DukeField a₁ a₂ ha₁ ha₁₂) := by
  obtain ⟨hr₀, hr₁, hr₂, _⟩ := duke_roots_bounds ha₁ ha₁₂
  have : (3 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
  have : (a₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast ha₁₂
  rw [dukeUnit1_coe]; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> linarith
theorem dukeUnit1_mem_totallyPosOrderUnits {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    dukeUnit1 a₁ a₂ ha₁ ha₁₂ ∈
      totallyPosOrderUnits (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeOrder a₁ a₂ ha₁ ha₁₂) :=
  (mem_totallyPosOrderUnits_iff _ _).mpr (dukeUnit1_embed_pos ha₁ ha₁₂)
theorem dukeUnit2_embed_signs {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
    let b₂ : DukeField a₁ a₂ ha₁ ha₁₂ := dukeUnit2 a₁ a₂ ha₁ ha₁₂
    σ 0 b₂ < 0 ∧ σ 1 b₂ < 0 ∧ 0 < σ 2 b₂ := by
  obtain ⟨hr₀, hr₁, hr₂, _⟩ := duke_roots_bounds ha₁ ha₁₂
  have : (3 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
  have : (a₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast ha₁₂
  dsimp only; simp only [dukeUnit2_coe, map_sub, map_intCast]; exact ⟨by linarith, by linarith,
    by linarith⟩
theorem dukeUnit2_not_mem_totallyPosOrderUnits {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    dukeUnit2 a₁ a₂ ha₁ ha₁₂ ∉
      totallyPosOrderUnits (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeOrder a₁ a₂ ha₁ ha₁₂) := by
  rw [mem_totallyPosOrderUnits_iff]; intro h; linarith [h 0, (dukeUnit2_embed_signs ha₁ ha₁₂).1]
theorem dukeUnit2_sq_mem_totallyPosOrderUnits {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ (2 : ℕ) ∈
      totallyPosOrderUnits (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeOrder a₁ a₂ ha₁ ha₁₂) := by
  rw [mem_totallyPosOrderUnits_iff]; obtain ⟨h0, h1, h2⟩ := dukeUnit2_embed_signs ha₁ ha₁₂
  intro i; change 0 < dukeEmbeddings a₁ a₂ ha₁ ha₁₂ i
    (((dukeUnit2 a₁ a₂ ha₁ ha₁₂ : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) :
      DukeField a₁ a₂ ha₁ ha₁₂) ^ 2)
  rw [map_pow]; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> nlinarith

private lemma abs_log_sub_log_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |Real.log u - Real.log v| ≤ |u - v| / min u v := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hu huv)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv), ← Real.log_div hv.ne' hu.ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos hv hu),
      show v / u - 1 = (v - u) / u by field_simp [hu.ne']]
  · rw [min_eq_right hvu, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu), ← Real.log_div hu.ne' hv.ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos hu hv),
      show u / v - 1 = (u - v) / v by field_simp [hv.ne']]
private lemma one_lt_log_four : (1 : ℝ) < Real.log 4 := by
  simpa using Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4)
private lemma abs_log_abs_sub_log_le_two {u A : ℝ} (hA : 2 ≤ A) (hu1 : A - 1 < u) (hu2 : u < A) :
    |Real.log |u| - Real.log A| ≤ 2 / A := by
  rw [abs_of_pos (by linarith : 0 < u)]
  refine (abs_log_sub_log_le (by linarith) (by linarith)).trans ?_
  rw [min_eq_left hu2.le, show |u - A| = A - u by rw [abs_of_neg (by linarith)]; ring]
  exact (div_le_div₀ zero_le_one (by linarith) (by linarith) (by linarith :
    (1 / 2 : ℝ) * A ≤ u)).trans (by ring_nf; rfl)
private lemma abs_log_abs_sub_log_le_one {u D : ℝ} (hD : 0 < D) (hu1 : D < u) (hu2 : u < D + 1) :
    |Real.log |u| - Real.log D| ≤ 1 / D := by
  rw [abs_of_pos (by linarith : 0 < u)]
  refine (abs_log_sub_log_le (by linarith) hD).trans ?_
  rw [min_eq_right hu1.le, abs_of_pos (by linarith)]
  exact div_le_div_of_nonneg_right (by linarith) hD.le

theorem duke_conjugate_log_bounds {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
    let b₁ := dukeUnit1 a₁ a₂ ha₁ ha₁₂; let b₂ := dukeUnit2 a₁ a₂ ha₁ ha₁₂
    let b₃ := dukeUnit3 a₁ a₂ ha₁ ha₁₂
    let y₁ := Real.log (a₁ : ℝ); let y₂ := Real.log (a₂ : ℝ)
    let y₃ := Real.log ((a₂ : ℝ) - (a₁ : ℝ))
    |Real.log |σ 1 (b₁ : DukeField a₁ a₂ ha₁ ha₁₂)| - y₁| ≤ 2 / (a₁ : ℝ) ∧
    |Real.log |σ 2 (b₁ : DukeField a₁ a₂ ha₁ ha₁₂)| - y₂| ≤ 1 / (a₂ : ℝ) ∧
    |Real.log |σ 0 (b₂ : DukeField a₁ a₂ ha₁ ha₁₂)| - y₁| ≤ 2 / (a₁ : ℝ) ∧
    |Real.log |σ 2 (b₂ : DukeField a₁ a₂ ha₁ ha₁₂)| - y₃| ≤ 1 / ((a₂ : ℝ) - (a₁ : ℝ)) ∧
    |Real.log |σ 0 (b₃ : DukeField a₁ a₂ ha₁ ha₁₂)| - y₂| ≤ 2 / (a₂ : ℝ) ∧
    |Real.log |σ 1 (b₃ : DukeField a₁ a₂ ha₁ ha₁₂)| - y₃| ≤ 1 / ((a₂ : ℝ) - (a₁ : ℝ)) := by
  obtain ⟨hr0, hr1, hr2, _⟩ := duke_roots_bounds ha₁ ha₁₂
  have ha1_3 : (3 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
  have ha12_lt : (a₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast ha₁₂
  dsimp only
  simp only [dukeUnit1_coe, dukeUnit2_coe, dukeUnit3_coe, map_sub, map_intCast]
  refine ⟨abs_log_abs_sub_log_le_two (by linarith) hr1.1 hr1.2,
    abs_log_abs_sub_log_le_one (by linarith) hr2.1 hr2.2, ?_,
    abs_log_abs_sub_log_le_one (by linarith) (by linarith) (by linarith), ?_, ?_⟩
  · rw [abs_sub_comm _ (a₁ : ℝ)]
    exact abs_log_abs_sub_log_le_two (A := (a₁ : ℝ)) (by linarith)
      (by linarith [hr0.2]) (by linarith [hr0.1])
  · rw [abs_sub_comm _ (a₂ : ℝ)]
    exact abs_log_abs_sub_log_le_two (A := (a₂ : ℝ)) (by linarith)
      (by linarith [hr0.2]) (by linarith [hr0.1])
  · rw [abs_sub_comm _ (a₂ : ℝ)]
    exact abs_log_abs_sub_log_le_one (D := (a₂ : ℝ) - (a₁ : ℝ)) (by linarith)
      (by linarith [hr1.2]) (by linarith [hr1.1])

theorem duke_minor_det_pos_and_eq {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
    let v₁ := cubicLogEmbed σ (dukeUnit1 a₁ a₂ ha₁ ha₁₂)
    let v₂ := cubicLogEmbed σ (dukeUnit2 a₁ a₂ ha₁ ha₁₂)
    let b₃ := dukeUnit3 a₁ a₂ ha₁ ha₁₂
    0 < (v₁ : EuclideanSpace ℝ (Fin 3)) 0 * (v₂ : EuclideanSpace ℝ (Fin 3)) 1 -
        (v₂ : EuclideanSpace ℝ (Fin 3)) 0 * (v₁ : EuclideanSpace ℝ (Fin 3)) 1 ∧
    (v₁ : EuclideanSpace ℝ (Fin 3)) 0 * (v₂ : EuclideanSpace ℝ (Fin 3)) 1 -
        (v₂ : EuclideanSpace ℝ (Fin 3)) 0 * (v₁ : EuclideanSpace ℝ (Fin 3)) 1 =
      Real.log |σ 0 (dukeUnit2 a₁ a₂ ha₁ ha₁₂ : DukeField a₁ a₂ ha₁ ha₁₂)| *
        Real.log |σ 1 (b₃ : DukeField a₁ a₂ ha₁ ha₁₂)| +
      Real.log |σ 0 (b₃ : DukeField a₁ a₂ ha₁ ha₁₂)| *
        Real.log |σ 1 (dukeUnit1 a₁ a₂ ha₁ ha₁₂ : DukeField a₁ a₂ ha₁ ha₁₂)| +
      Real.log |σ 0 (b₃ : DukeField a₁ a₂ ha₁ ha₁₂)| *
        Real.log |σ 1 (b₃ : DukeField a₁ a₂ ha₁ ha₁₂)| := by
  obtain ⟨hr₀, hr₁, _, _⟩ := duke_roots_bounds ha₁ ha₁₂
  have ha1_3 : (3 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
  have ha12_lt : (a₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast ha₁₂
  dsimp only; set σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
  set b₁ := dukeUnit1 a₁ a₂ ha₁ ha₁₂; set b₂ := dukeUnit2 a₁ a₂ ha₁ ha₁₂
  set b₃ := dukeUnit3 a₁ a₂ ha₁ ha₁₂
  refine (and_iff_right_of_imp fun hid ↦ ?_).mpr ?_
  · rw [hid]; dsimp only [b₁, b₂, b₃]
    simp only [dukeUnit1_coe, dukeUnit2_coe, dukeUnit3_coe, map_sub, map_intCast]
    refine add_pos (add_pos (mul_pos (Real.log_pos ?_) (Real.log_pos ?_)) (mul_pos
      (Real.log_pos ?_) (Real.log_pos ?_))) (mul_pos (Real.log_pos ?_) (Real.log_pos ?_)) <;>
      [rw [abs_of_neg (by linarith)]; rw [abs_of_neg (by linarith)];
       rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)];
       rw [abs_of_neg (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
  · have hc (k : Fin 3) := congrArg (fun v : CartanSubspace ↦ (v : EuclideanSpace ℝ (Fin 3)) k)
      (show cubicLogEmbed σ b₁ + cubicLogEmbed σ b₂ + cubicLogEmbed σ b₃ = 0 by
        rw [← cubicLogEmbed_mul, ← cubicLogEmbed_mul, dukeUnits_mul_eq_one, cubicLogEmbed_one])
    simp only [Submodule.coe_add, PiLp.add_apply, Submodule.coe_zero, PiLp.zero_apply,
      cubicLogEmbed_apply] at hc ⊢
    linear_combination Real.log |σ 1 (b₂ : DukeField a₁ a₂ ha₁ ha₁₂)| * hc 0 -
      (Real.log |σ 0 (b₂ : DukeField a₁ a₂ ha₁ ha₁₂)| +
        Real.log |σ 0 (b₃ : DukeField a₁ a₂ ha₁ ha₁₂)|) * hc 1

/-- The logarithmic sublattice $\psi(\langle \alpha, \alpha - a_1, \alpha - a_2 \rangle) \le
\mathfrak{a}$ of Lemma 3.2 (`le:regulator_of_units`). -/
def dukeUnitSubgroupLattice (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    Submodule ℤ CartanSubspace :=
  Submodule.span ℤ
    {cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit1 a₁ a₂ ha₁ ha₁₂),
     cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit2 a₁ a₂ ha₁ ha₁₂),
     cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit3 a₁ a₂ ha₁ ha₁₂)}
theorem dukeUnitSubgroupLattice_eq_span_pair (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    dukeUnitSubgroupLattice a₁ a₂ ha₁ ha₁₂ =
      Submodule.span ℤ
        {cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit1 a₁ a₂ ha₁ ha₁₂),
         cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit2 a₁ a₂ ha₁ ha₁₂)} := by
  rw [dukeUnitSubgroupLattice]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono fun v hv ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢; tauto)
  rintro v (rfl | rfl | rfl) <;> [exact Submodule.subset_span (by simp);
    exact Submodule.subset_span (by simp);
    exact show cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit3 a₁ a₂ ha₁ ha₁₂) ∈ _ by
      rw [dukeUnit3_eq_inv_mul, cubicLogEmbed_inv, cubicLogEmbed_mul]
      exact neg_mem (add_mem (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp)))]
theorem dukeUnitSubgroupLattice_le (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    dukeUnitSubgroupLattice a₁ a₂ ha₁ ha₁₂ ≤
      cubicOrderCartanLattice (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeOrder a₁ a₂ ha₁ ha₁₂) := by
  rw [dukeUnitSubgroupLattice_eq_span_pair, Submodule.span_le]
  rintro v (rfl | rfl) <;> exact (mem_cubicOrderCartanLattice_iff _ _).mpr ⟨_, rfl⟩
instance instDiscreteTopologyDukeUnitSubgroupLattice (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    DiscreteTopology (dukeUnitSubgroupLattice a₁ a₂ ha₁ ha₁₂) :=
  DiscreteTopology.of_continuous_injective
    (f := fun y : dukeUnitSubgroupLattice a₁ a₂ ha₁ ha₁₂ ↦
      (⟨y.1, dukeUnitSubgroupLattice_le a₁ a₂ ha₁ ha₁₂ y.2⟩ :
        cubicOrderCartanLattice (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeOrder a₁ a₂ ha₁ ha₁₂)))
    (continuous_subtype_val.subtype_mk _)
    (fun _ _ hab ↦ Subtype.ext (congrArg
      (fun z : cubicOrderCartanLattice (dukeEmbeddings a₁ a₂ ha₁ ha₁₂)
        (dukeOrder a₁ a₂ ha₁ ha₁₂) ↦ z.1) hab))
private lemma linearIndependent_dukeLogUnits (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    LinearIndependent ℝ
      ![cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit1 a₁ a₂ ha₁ ha₁₂),
        cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit2 a₁ a₂ ha₁ ha₁₂)] := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
  have hc0 := congrArg (fun v : CartanSubspace ↦ (v : EuclideanSpace ℝ (Fin 3)) 0) hc
  have hc1 := congrArg (fun v : CartanSubspace ↦ (v : EuclideanSpace ℝ (Fin 3)) 1) hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_add, Submodule.coe_smul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Submodule.coe_zero, PiLp.zero_apply] at hc0 hc1
  have hdet := (duke_minor_det_pos_and_eq ha₁ ha₁₂).1.ne'
  set v₁ := cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit1 a₁ a₂ ha₁ ha₁₂)
  set v₂ := cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit2 a₁ a₂ ha₁ ha₁₂)
  intro i; fin_cases i
  · change c 0 = 0
    exact (mul_eq_zero.mp (by linear_combination (v₂ : EuclideanSpace ℝ (Fin 3)) 1 * hc0 -
      (v₂ : EuclideanSpace ℝ (Fin 3)) 0 * hc1)).resolve_right hdet
  · change c 1 = 0
    exact (mul_eq_zero.mp (by linear_combination -(v₁ : EuclideanSpace ℝ (Fin 3)) 1 * hc0 +
      (v₁ : EuclideanSpace ℝ (Fin 3)) 0 * hc1)).resolve_right hdet
private lemma linearIndependent_int_dukeLogUnits (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    LinearIndependent ℤ
      ![cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit1 a₁ a₂ ha₁ ha₁₂),
        cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit2 a₁ a₂ ha₁ ha₁₂)] :=
  Fintype.linearIndependent_iff.mpr fun z hz i ↦ Int.cast_eq_zero.mp <|
    Fintype.linearIndependent_iff.mp (linearIndependent_dukeLogUnits a₁ a₂ ha₁ ha₁₂)
      (fun i ↦ (z i : ℝ)) (by simpa [Int.cast_smul_eq_zsmul] using hz) i
private lemma range_dukeLogUnits_eq (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    Set.range ![cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit1 a₁ a₂ ha₁ ha₁₂),
        cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit2 a₁ a₂ ha₁ ha₁₂)] =
      {cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit1 a₁ a₂ ha₁ ha₁₂),
       cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit2 a₁ a₂ ha₁ ha₁₂)} := by
  ext v; simp; tauto
instance instIsZLatticeDukeUnitSubgroupLattice (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    IsZLattice ℝ (dukeUnitSubgroupLattice a₁ a₂ ha₁ ha₁₂) where
  span_top := by
    let bℝ := basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_dukeLogUnits a₁ a₂ ha₁ ha₁₂) (by simp [finrank_cartanSubspace])
    rw [eq_top_iff, ← bℝ.span_eq, Submodule.span_le]; rintro v ⟨i, rfl⟩
    refine Submodule.subset_span ?_
    rw [dukeUnitSubgroupLattice_eq_span_pair, ← range_dukeLogUnits_eq]
    exact Submodule.subset_span ⟨i, by simp [bℝ]⟩

/-- The `2 × 2` family regulator of $(b_1, b_2)$ in $K^{(a_1, a_2)}$. -/
def dukeRegOfUnits (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) : ℝ :=
  let O := dukeOrder a₁ a₂ ha₁ ha₁₂
  regOfFamily (![(O.unitsMulEquivUnitSubgroup (dukeUnit1 a₁ a₂ ha₁ ha₁₂) :
      (𝓞 (DukeField a₁ a₂ ha₁ ha₁₂))ˣ),
    (O.unitsMulEquivUnitSubgroup (dukeUnit2 a₁ a₂ ha₁ ha₁₂) :
      (𝓞 (DukeField a₁ a₂ ha₁ ha₁₂))ˣ)] ∘
    finCongr (rank_eq_two_of_isTotallyReal_of_finrank_eq_three (finrank_dukeField a₁ a₂ ha₁ ha₁₂)))
private lemma dukeRegOfUnits_eq_minor (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
    let b₁ := dukeUnit1 a₁ a₂ ha₁ ha₁₂; let b₂ := dukeUnit2 a₁ a₂ ha₁ ha₁₂
    dukeRegOfUnits a₁ a₂ ha₁ ha₁₂ =
      (cubicLogEmbed σ b₁ : EuclideanSpace ℝ (Fin 3)) 0 *
        (cubicLogEmbed σ b₂ : EuclideanSpace ℝ (Fin 3)) 1 -
      (cubicLogEmbed σ b₂ : EuclideanSpace ℝ (Fin 3)) 0 *
        (cubicLogEmbed σ b₁ : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [dukeRegOfUnits, (dukeOrder a₁ a₂ ha₁ ha₁₂).regOfFamily_cubic_eq_abs_sub
    (finrank_dukeField a₁ a₂ ha₁ ha₁₂) (dukeEmbeddings a₁ a₂ ha₁ ha₁₂)
    (dukeUnit1 a₁ a₂ ha₁ ha₁₂) (dukeUnit2 a₁ a₂ ha₁ ha₁₂)]
  simp only [← cubicLogEmbed_apply]; exact abs_of_pos (duke_minor_det_pos_and_eq ha₁ ha₁₂).1
theorem covolume_dukeUnitSubgroupLattice_div_sqrt_three
    (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    (1 / Real.sqrt 3) * ZLattice.covolume (dukeUnitSubgroupLattice a₁ a₂ ha₁ ha₁₂) =
      dukeRegOfUnits a₁ a₂ ha₁ ha₁₂ := by
  let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
  let v₁ := cubicLogEmbed σ (dukeUnit1 a₁ a₂ ha₁ ha₁₂)
  let v₂ := cubicLogEmbed σ (dukeUnit2 a₁ a₂ ha₁ ha₁₂)
  let bℤ : Module.Basis (Fin 2) ℤ (dukeUnitSubgroupLattice a₁ a₂ ha₁ ha₁₂) :=
    (Module.Basis.span (linearIndependent_int_dukeLogUnits a₁ a₂ ha₁ ha₁₂)).map
      (LinearEquiv.ofEq _ _ (by rw [dukeUnitSubgroupLattice_eq_span_pair, range_dukeLogUnits_eq]))
  have hcov_sq :=
    (ZLattice.covolume_sq_eq_det_gram (dukeUnitSubgroupLattice a₁ a₂ ha₁ ha₁₂) bℤ).symm
  rw [Matrix.det_fin_two] at hcov_sq
  simp only [Matrix.gram_apply, show (bℤ 0 : CartanSubspace) = v₁ by simp [bℤ, v₁, σ],
    show (bℤ 1 : CartanSubspace) = v₂ by simp [bℤ, v₂, σ]] at hcov_sq
  have hgram3 : @inner ℝ CartanSubspace _ v₁ v₁ * @inner ℝ CartanSubspace _ v₂ v₂ -
      @inner ℝ CartanSubspace _ v₁ v₂ * @inner ℝ CartanSubspace _ v₂ v₁ =
      3 * (dukeRegOfUnits a₁ a₂ ha₁ ha₁₂) ^ 2 := by
    rw [dukeRegOfUnits_eq_minor]
    simp only [Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three]
    rw [show (v₁ : EuclideanSpace ℝ (Fin 3)) 2 = -((v₁ : EuclideanSpace ℝ (Fin 3)) 0 +
          (v₁ : EuclideanSpace ℝ (Fin 3)) 1) by linarith [mem_cartanSubspace_iff.mp v₁.2],
      show (v₂ : EuclideanSpace ℝ (Fin 3)) 2 = -((v₂ : EuclideanSpace ℝ (Fin 3)) 0 +
          (v₂ : EuclideanSpace ℝ (Fin 3)) 1) by linarith [mem_cartanSubspace_iff.mp v₂.2]]; ring
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hreg_pos : 0 < dukeRegOfUnits a₁ a₂ ha₁ ha₁₂ := by
    rw [dukeRegOfUnits_eq_minor]; exact (duke_minor_det_pos_and_eq ha₁ ha₁₂).1
  rw [(sq_eq_sq₀ (ZLattice.covolume_pos _ volume).le (mul_pos hs3 hreg_pos).le).mp
    (by rw [mul_pow, Real.sq_sqrt (by norm_num), ← hcov_sq, hgram3])]
  field_simp [hs3.ne']
theorem dukeRegOfUnits_pos {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    0 < dukeRegOfUnits a₁ a₂ ha₁ ha₁₂ := by
  rw [← covolume_dukeUnitSubgroupLattice_div_sqrt_three]
  exact mul_pos (by positivity) (ZLattice.covolume_pos _ volume)
theorem duke_leading_det_eq (y₁ y₂ y₃ : ℝ) :
    Matrix.det !![y₁ + y₂, y₁; y₁, y₁ + y₃] = y₁ * y₂ + y₂ * y₃ + y₃ * y₁ := by
  rw [Matrix.det_fin_two]; simp; ring

private lemma abs_mul_approx_le {X Y x y M η : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M)
    (hy0 : 0 ≤ y) (hyM : y ≤ M) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hM1 : 1 ≤ M)
    (hX : |X - x| ≤ 2 * η) (hY : |Y - y| ≤ 2 * η) : |X * Y - x * y| ≤ 8 * M * η := by
  rw [show X * Y - x * y = (X - x) * y + x * (Y - y) + (X - x) * (Y - y) by ring]
  have h1 : |(X - x) * y + x * (Y - y) + (X - x) * (Y - y)| ≤
      |X - x| * y + x * |Y - y| + |X - x| * |Y - y| := by
    linarith [abs_add_le ((X - x) * y + x * (Y - y)) ((X - x) * (Y - y)),
      abs_add_le ((X - x) * y) (x * (Y - y)), abs_mul (X - x) (Y - y),
      show |(X - x) * y| = |X - x| * y by rw [abs_mul, abs_of_nonneg hy0],
      show |x * (Y - y)| = x * |Y - y| by rw [abs_mul, abs_of_nonneg hx0]]
  nlinarith [mul_le_mul hX hyM hy0 (by positivity),
    mul_le_mul hxM hY (abs_nonneg _) (by linarith), mul_le_mul hX hY (abs_nonneg _) (by positivity)]
private lemma duke_units_regulator_approx_explicit {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    let y₁ := Real.log (a₁ : ℝ); let y₂ := Real.log (a₂ : ℝ)
    let y₃ := Real.log ((a₂ : ℝ) - (a₁ : ℝ))
    |dukeRegOfUnits a₁ a₂ ha₁ ha₁₂ - (y₁ * y₂ + y₂ * y₃ + y₃ * y₁)| ≤
      24 * max y₁ (max y₂ y₃) * max (1 / (a₁ : ℝ)) (1 / ((a₂ : ℝ) - (a₁ : ℝ))) := by
  have : (3 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
  have : (a₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast ha₁₂
  dsimp only; set y₁ := Real.log (a₁ : ℝ); set y₂ := Real.log (a₂ : ℝ)
  set y₃ := Real.log ((a₂ : ℝ) - a₁); set M := max y₁ (max y₂ y₃)
  set η := max (1 / (a₁ : ℝ)) (1 / ((a₂ : ℝ) - (a₁ : ℝ)))
  obtain ⟨hC, _, hA, _, hB, hE⟩ := duke_conjugate_log_bounds ha₁ ha₁₂
  have hy1M : y₁ ≤ M := le_max_left _ _; have hy2M : y₂ ≤ M := (le_max_left _ _).trans
    (le_max_right _ _); have hy3M : y₃ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM1 : 1 ≤ M := one_lt_log_four.le.trans
    ((Real.log_le_log (by norm_num) (by linarith : (4 : ℝ) ≤ a₂)).trans hy2M)
  have h1a : 1 / (a₁ : ℝ) ≤ η := le_max_left _ _
  have h1a2 : 1 / (a₂ : ℝ) ≤ η :=
    (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith : (a₁ : ℝ) ≤ a₂)).trans h1a
  have hη0 : 0 ≤ η := (div_nonneg zero_le_one (by linarith)).trans h1a
  have hη1 : η ≤ 1 := max_le (div_le_one_of_le₀ (by linarith) (by linarith))
    (div_le_one_of_le₀ (by linarith) (by linarith))
  have hAE := abs_mul_approx_le (Real.log_nonneg (by linarith)) hy1M (Real.log_nonneg (by linarith))
    hy3M hη0 hη1 hM1 (hA.trans (by rw [div_eq_mul_one_div]; linarith))
    (hE.trans (by linarith [le_max_right (1 / (a₁ : ℝ)) (1 / ((a₂ : ℝ) - (a₁ : ℝ)))]))
  have hBC := abs_mul_approx_le (Real.log_nonneg (by linarith)) hy2M (Real.log_nonneg (by linarith))
    hy1M hη0 hη1 hM1 (hB.trans (by rw [div_eq_mul_one_div]; linarith))
    (hC.trans (by rw [div_eq_mul_one_div]; linarith))
  have hBE := abs_mul_approx_le (Real.log_nonneg (by linarith)) hy2M (Real.log_nonneg (by linarith))
    hy3M hη0 hη1 hM1 (hB.trans (by rw [div_eq_mul_one_div]; linarith))
    (hE.trans (by linarith [le_max_right (1 / (a₁ : ℝ)) (1 / ((a₂ : ℝ) - (a₁ : ℝ)))]))
  rw [(dukeRegOfUnits_eq_minor a₁ a₂ ha₁ ha₁₂).trans (duke_minor_det_pos_and_eq ha₁ ha₁₂).2]
  rw [abs_le] at hAE hBC hBE ⊢; exact ⟨by linarith, by linarith⟩

/-- **Lemma 3.2** (`le:regulator_of_units`): for $y_1 = \log a_1$, $y_2 = \log a_2$, and
$y_3 = \log(a_2 - a_1)$, $\frac{1}{\sqrt{3}}\,\mathrm{covol}(\psi(\langle \alpha, \alpha - a_1,
\alpha - a_2 \rangle)) = (y_1 y_2 + y_2 y_3 + y_3 y_1) + O(\max\{y_1, y_2, y_3\}
\max\{a_1^{-1}, (a_2 - a_1)^{-1}\})$ uniformly in $3 \le a_1 < a_2$. -/
theorem duke_units_regulator_approx :
    ∃ C_reg : ℝ, 0 < C_reg ∧
      ∀ (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂),
        let y₁ := Real.log (a₁ : ℝ); let y₂ := Real.log (a₂ : ℝ)
        let y₃ := Real.log ((a₂ : ℝ) - (a₁ : ℝ))
        |(1 / Real.sqrt 3) * ZLattice.covolume (dukeUnitSubgroupLattice a₁ a₂ ha₁ ha₁₂) -
            (y₁ * y₂ + y₂ * y₃ + y₃ * y₁)| ≤
          C_reg * max y₁ (max y₂ y₃) *
            max (1 / (a₁ : ℝ)) (1 / ((a₂ : ℝ) - (a₁ : ℝ))) :=
  ⟨24, by norm_num, fun _ _ ha₁ ha₁₂ ↦ by
    rw [covolume_dukeUnitSubgroupLattice_div_sqrt_three]
    exact duke_units_regulator_approx_explicit ha₁ ha₁₂⟩

private lemma duke_discriminant_approx_explicit {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    let y₁ := Real.log (a₁ : ℝ); let y₂ := Real.log (a₂ : ℝ)
    let y₃ := Real.log ((a₂ : ℝ) - (a₁ : ℝ))
    |(1 / 2 : ℝ) * Real.log (((dukeOrder a₁ a₂ ha₁ ha₁₂).discr : ℝ) / 4) - (y₁ + y₂ + y₃)| ≤
      10 * max (1 / (a₁ : ℝ)) (1 / ((a₂ : ℝ) - (a₁ : ℝ))) + Real.log 2 := by
  obtain ⟨hr₀, hr₁, hr₂, _⟩ := duke_roots_bounds ha₁ ha₁₂
  have : (3 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
  have : (a₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast ha₁₂
  dsimp only; set σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
  set r₀ := σ 0 (dukeRoot a₁ a₂ ha₁ ha₁₂); set r₁ := σ 1 (dukeRoot a₁ a₂ ha₁ ha₁₂)
  set r₂ := σ 2 (dukeRoot a₁ a₂ ha₁ ha₁₂); set η := max (1 / (a₁ : ℝ)) (1 / ((a₂ : ℝ) - a₁))
  have hdisc : ((dukeOrder a₁ a₂ ha₁ ha₁₂).discr : ℝ) = ((r₀ - r₁) * (r₀ - r₂) * (r₁ - r₂)) ^ 2 :=
    monogenicCubicOrder_discr_eq_prod_sub_sq (finrank_dukeField a₁ a₂ ha₁ ha₁₂) σ
      (dukeRoot a₁ a₂ ha₁ ha₁₂) (isIntegral_dukeRoot a₁ a₂ ha₁ ha₁₂)
      (adjoin_rat_dukeRoot a₁ a₂ ha₁ ha₁₂)
  have hd01 : 0 < r₁ - r₀ := by linarith
  have hd02 : 0 < r₂ - r₀ := by linarith
  have hd12 : 0 < r₂ - r₁ := by linarith
  have hlog_disc : (1 / 2 : ℝ) * Real.log (((dukeOrder a₁ a₂ ha₁ ha₁₂).discr : ℝ) / 4) =
      Real.log (r₁ - r₀) + Real.log (r₂ - r₀) + Real.log (r₂ - r₁) - Real.log 2 := by
    rw [show ((dukeOrder a₁ a₂ ha₁ ha₁₂).discr : ℝ) / 4 =
        ((r₁ - r₀) * (r₂ - r₀) * (r₂ - r₁) / 2) ^ 2 by rw [hdisc]; ring,
      Real.log_pow, Nat.cast_ofNat, Real.log_div (by positivity) two_ne_zero,
      Real.log_mul (by positivity) hd12.ne', Real.log_mul hd01.ne' hd02.ne']; ring
  have he1 : |Real.log (r₁ - r₀) - Real.log (a₁ : ℝ)| ≤ 6 * η := by
    refine (abs_log_sub_log_le hd01 (by linarith)).trans ?_
    rw [min_eq_left (by linarith), abs_of_neg (by linarith : r₁ - r₀ - a₁ < 0)]
    refine (div_le_div₀ zero_le_two (by linarith) (by linarith)
      (by linarith : (1 / 3 : ℝ) * (a₁ : ℝ) ≤ r₁ - r₀)).trans ?_
    rw [show (2 : ℝ) / ((1 / 3 : ℝ) * (a₁ : ℝ)) = 6 * (1 / (a₁ : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have he2 : |Real.log (r₂ - r₀) - Real.log (a₂ : ℝ)| ≤ 2 * η := by
    refine (abs_log_sub_log_le hd02 (by linarith)).trans ?_
    refine (div_le_div₀ zero_le_one (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
      (le_min (by linarith) (by linarith : (1 / 2 : ℝ) * (a₂ : ℝ) ≤ (a₂ : ℝ)))).trans ?_
    rw [show (1 : ℝ) / ((1 / 2 : ℝ) * (a₂ : ℝ)) = 2 * (1 / (a₂ : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left zero_le_one (by linarith)
      (by linarith : (a₁ : ℝ) ≤ a₂)).trans (le_max_left _ _)) zero_le_two
  have he3 : |Real.log (r₂ - r₁) - Real.log ((a₂ : ℝ) - (a₁ : ℝ))| ≤ 2 * η := by
    refine (abs_log_sub_log_le hd12 (by linarith)).trans ?_
    rw [min_eq_right (by linarith), abs_of_pos (by linarith : 0 < r₂ - r₁ - ((a₂ : ℝ) - a₁))]
    refine (div_le_div_of_nonneg_right (by linarith : r₂ - r₁ - ((a₂ : ℝ) - a₁) ≤ 2)
      (by linarith)).trans ?_
    rw [show (2 : ℝ) / ((a₂ : ℝ) - a₁) = 2 * (1 / ((a₂ : ℝ) - a₁)) by ring]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two
  rw [hlog_disc]; rw [abs_le] at he1 he2 he3 ⊢
  have := Real.log_pos one_lt_two; exact ⟨by linarith, by linarith⟩

/-- **Lemma 3.3** (`le:discriminant`): $\frac{1}{2}\log(\mathrm{disc}(\mathcal{O}^{(a_1, a_2)})/4)
= (y_1 + y_2 + y_3) + \varepsilon$ with $|\varepsilon| \le C \max\{a_1^{-1}, (a_2 - a_1)^{-1}\}
+ \log 2$ uniformly in $3 \le a_1 < a_2$. -/
theorem duke_discriminant_approx :
    ∃ C_disc : ℝ, 0 < C_disc ∧
      ∀ (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂),
        let y₁ := Real.log (a₁ : ℝ); let y₂ := Real.log (a₂ : ℝ)
        let y₃ := Real.log ((a₂ : ℝ) - (a₁ : ℝ))
        |(1 / 2 : ℝ) * Real.log (((dukeOrder a₁ a₂ ha₁ ha₁₂).discr : ℝ) / 4) -
            (y₁ + y₂ + y₃)| ≤
          C_disc * max (1 / (a₁ : ℝ)) (1 / ((a₂ : ℝ) - (a₁ : ℝ))) + Real.log 2 :=
  ⟨10, by norm_num, fun _ _ ha₁ ha₁₂ ↦ duke_discriminant_approx_explicit ha₁ ha₁₂⟩

/-! ### 4. Proposition 3.4 (unit generation above threshold) and positive units -/

/-- Explicit threshold constant $C = 2^{150} > 0$ for Proposition 3.4. -/
def dukeThreshold : ℝ := (2 : ℝ) ^ (150 : ℕ)
theorem dukeThreshold_def : dukeThreshold = (2 : ℝ) ^ (150 : ℕ) := by rw [dukeThreshold]
attribute [irreducible] dukeThreshold
theorem dukeThreshold_pos : 0 < dukeThreshold := by rw [dukeThreshold_def]; positivity
theorem three_le_of_dukeThreshold_lt {a₁ : ℤ} (h : dukeThreshold < (a₁ : ℝ)) : 3 ≤ a₁ := by
  rw [dukeThreshold_def] at h
  exact_mod_cast (lt_trans (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (150 : ℕ)) h).le
theorem lt_of_dukeThreshold_lt_sub {a₁ a₂ : ℤ} (h : dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ)) :
    a₁ < a₂ := by exact_mod_cast sub_pos.mp (dukeThreshold_pos.trans h)

/-- **Proposition 3.4** (`pr:proposition_polynom-units-orders`): whenever $a_1 > C$ and
$a_2 - a_1 > C$ (`C = dukeThreshold`), $(\mathcal{O}^{(a_1, a_2)})^\times =
\langle \alpha, \alpha - a_1, \pm 1 \rangle$. -/
theorem duke_units_generated_above_threshold {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (hta₁ : dukeThreshold < (a₁ : ℝ)) (hta₁₂ : dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ)) :
    Subgroup.closure {dukeUnit1 a₁ a₂ ha₁ ha₁₂, dukeUnit2 a₁ a₂ ha₁ ha₁₂, -1} =
      (⊤ : Subgroup (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ) := by
  let O := dukeOrder a₁ a₂ ha₁ ha₁₂
  let b₁ := dukeUnit1 a₁ a₂ ha₁ ha₁₂; let b₂ := dukeUnit2 a₁ a₂ ha₁ ha₁₂
  have hr := rank_eq_two_of_isTotallyReal_of_finrank_eq_three (finrank_dukeField a₁ a₂ ha₁ ha₁₂)
  let u : Fin (NumberField.Units.rank (DukeField a₁ a₂ ha₁ ha₁₂)) → O.toSubalgebraˣ :=
    ![b₁, b₂] ∘ finCongr hr
  have hu_reg : regOfFamily (fun i ↦ (O.unitsMulEquivUnitSubgroup (u i) :
      (𝓞 (DukeField a₁ a₂ ha₁ ha₁₂))ˣ)) = dukeRegOfUnits a₁ a₂ ha₁ ha₁₂ := by
    rw [dukeRegOfUnits]; congr 1; ext i; simp only [Function.comp_apply, u]
    generalize finCongr hr i = j; fin_cases j <;> rfl
  have hu_max : IsMaxRank (fun i ↦ (O.unitsMulEquivUnitSubgroup (u i) :
      (𝓞 (DukeField a₁ a₂ ha₁ ha₁₂))ˣ)) := by
    rw [← regOfFamily_ne_zero_iff, hu_reg]; exact (dukeRegOfUnits_pos ha₁ ha₁₂).ne'
  rw [dukeThreshold_def] at hta₁ hta₁₂
  have hlog_thr : (100 : ℝ) < Real.log ((2 : ℝ) ^ (150 : ℕ)) := by
    rw [Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_gt_d9]
  set y₁ := Real.log (a₁ : ℝ); set y₂ := Real.log (a₂ : ℝ); set y₃ := Real.log ((a₂ : ℝ) - a₁)
  have hy1_100 : 100 ≤ y₁ := (hlog_thr.trans (Real.log_lt_log (by positivity) hta₁)).le
  have hy3_100 : 100 ≤ y₃ := (hlog_thr.trans (Real.log_lt_log (by positivity) hta₁₂)).le
  have hy12 : y₁ ≤ y₂ := Real.log_le_log (by linarith) (by linarith)
  have hy32 : y₃ ≤ y₂ := Real.log_le_log (by linarith) (by linarith)
  have hη : max (1 / (a₁ : ℝ)) (1 / ((a₂ : ℝ) - (a₁ : ℝ))) ≤ 1 / 100 := max_le
    (one_div_le_one_div_of_le (by norm_num) (lt_trans (by norm_num) hta₁).le)
    (one_div_le_one_div_of_le (by norm_num) (lt_trans (by norm_num) hta₁₂).le)
  set S := y₁ * y₂ + y₂ * y₃ + y₃ * y₁; set T := y₁ + y₂ + y₃
  have hT_le_S : 200 * T ≤ 3 * S := by nlinarith
  have hT2_ge : 3 * S ≤ T ^ 2 := by
    nlinarith [sq_nonneg (y₁ - y₂), sq_nonneg (y₂ - y₃), sq_nonneg (y₃ - y₁)]
  set w := (1 / 2 : ℝ) * Real.log ((O.discr : ℝ) / 4)
  have hw_lo : T - 2 ≤ w := by
    have := (abs_le.mp (duke_discriminant_approx_explicit ha₁ ha₁₂)).1
    have := mul_le_mul_of_nonneg_left hη (by norm_num : (0 : ℝ) ≤ 10)
    have := Real.log_le_sub_one_of_pos zero_lt_two; dsimp [w] at *; linarith
  have hw_sq : (T - 2) ^ 2 ≤ w ^ 2 := by nlinarith
  have hcusick' : (1 / 4 : ℝ) * w ^ 2 ≤ O.regulator := by
    linarith [(cusick_cubic_order_regulator_bound (finrank_dukeField a₁ a₂ ha₁ ha₁₂) O).2,
      show (1 / 16 : ℝ) * (Real.log ((O.discr : ℝ) / 4)) ^ 2 = (1 / 4 : ℝ) * w ^ 2 by
        dsimp [w]; ring]
  have hreg_hi : dukeRegOfUnits a₁ a₂ ha₁ ha₁₂ ≤ (101 / 100 : ℝ) * S := by
    have hu_up := (abs_le.mp (duke_units_regulator_approx_explicit ha₁ ha₁₂)).2
    rw [max_eq_left hy32, max_eq_right hy12] at hu_up
    have : 200 * y₂ ≤ S := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hη (by linarith : 0 ≤ 24 * y₂)]
  have hlt : regOfFamily (fun i ↦ (O.unitsMulEquivUnitSubgroup (u i) :
      (𝓞 (DukeField a₁ a₂ ha₁ ha₁₂))ˣ)) < 2 * O.regulator := by
    rw [hu_reg]; have : (7 / 10 : ℝ) * S ≤ O.regulator := by nlinarith
    linarith [show 0 < S by nlinarith]
  have hset : Set.range u ∪ {-1} = {b₁, b₂, -1} := by
    ext x; simp only [u, Set.mem_union, Set.mem_range, Function.comp_apply, Set.mem_singleton_iff,
      Set.mem_insert_iff]
    refine ⟨fun hx ↦ hx.elim (fun ⟨i, hi⟩ ↦ ?_) (fun h ↦ Or.inr (Or.inr h)), fun hx ↦ ?_⟩
    · generalize finCongr hr i = j at hi; subst hi; fin_cases j <;> simp
    · rcases hx with rfl | rfl | rfl <;>
        [exact Or.inl ⟨(finCongr hr).symm 0, by simp⟩;
         exact Or.inl ⟨(finCongr hr).symm 1, by simp⟩; exact Or.inr rfl]
  rw [← hset]; exact O.closure_eq_top_of_regOfFamily_lt_two_mul_regulator hu_max hlt

theorem duke_unit_repr_unique {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    {ε₁ ε₂ : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ}
    (hε₁ : ε₁ ∈ ({1, -1} : Set (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ))
    (hε₂ : ε₂ ∈ ({1, -1} : Set (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ)) {m₁ n₁ m₂ n₂ : ℤ}
    (heq : ε₁ * dukeUnit1 a₁ a₂ ha₁ ha₁₂ ^ m₁ * dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ n₁ =
      ε₂ * dukeUnit1 a₁ a₂ ha₁ ha₁₂ ^ m₂ * dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ n₂) :
    ε₁ = ε₂ ∧ m₁ = m₂ ∧ n₁ = n₂ := by
  let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
  have hlog₁ : cubicLogEmbed σ ε₁ = 0 := by rcases hε₁ with rfl | rfl <;> simp
  have hlog₂ : cubicLogEmbed σ ε₂ = 0 := by rcases hε₂ with rfl | rfl <;> simp
  have hlog := congrArg (cubicLogEmbed σ) heq
  simp only [cubicLogEmbed_mul, cubicLogEmbed_zpow, hlog₁, hlog₂, zero_add] at hlog
  have hz := Fintype.linearIndependent_iff.mp (linearIndependent_int_dukeLogUnits a₁ a₂ ha₁ ha₁₂)
    ![m₁ - m₂, n₁ - n₂] (by rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zsmul]; rw [← sub_eq_zero] at hlog; convert hlog using 1; abel)
  obtain ⟨rfl, rfl⟩ : m₁ = m₂ ∧ n₁ = n₂ := ⟨sub_eq_zero.mp (by simpa using hz 0),
    sub_eq_zero.mp (by simpa using hz 1)⟩
  exact ⟨mul_right_cancel (mul_right_cancel heq), rfl, rfl⟩

theorem exists_duke_unit_repr {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (hta₁ : dukeThreshold < (a₁ : ℝ)) (hta₁₂ : dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ))
    (u : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ) :
    ∃ ε ∈ ({1, -1} : Set (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ), ∃ m n : ℤ,
      u = ε * dukeUnit1 a₁ a₂ ha₁ ha₁₂ ^ m * dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ n := by
  let b₁ := dukeUnit1 a₁ a₂ ha₁ ha₁₂; let b₂ := dukeUnit2 a₁ a₂ ha₁ ha₁₂
  let H : Subgroup (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ :=
    { carrier := {w | ∃ ε ∈ ({1, -1} : Set _), ∃ m n : ℤ, w = ε * b₁ ^ m * b₂ ^ n}
      one_mem' := ⟨1, by simp, 0, 0, by simp⟩
      mul_mem' := by rintro _ _ ⟨ε₁, hε₁, m₁, n₁, rfl⟩ ⟨ε₂, hε₂, m₂, n₂, rfl⟩; exact
        ⟨ε₁ * ε₂, by rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp,
          m₁ + m₂, n₁ + n₂, by simp only [_root_.zpow_add, mul_assoc]; simp only [mul_left_comm]⟩
      inv_mem' := by rintro _ ⟨ε, hε, m, n, rfl⟩; exact ⟨ε⁻¹,
        by rcases hε with rfl | rfl <;> simp, -m, -n,
        by simp only [_root_.zpow_neg, _root_.mul_inv_rev]; rw [mul_comm (b₂ ^ n)⁻¹ _]
           simp only [mul_assoc]; rw [mul_left_comm (b₁ ^ m)⁻¹ ε⁻¹]⟩ }
  have hle : Subgroup.closure {b₁, b₂, -1} ≤ H := (Subgroup.closure_le H).mpr (by
    rintro w (rfl | rfl | rfl) <;> [exact ⟨1, by simp, 1, 0, by simp⟩;
      exact ⟨1, by simp, 0, 1, by simp⟩; exact ⟨-1, by simp, 0, 0, by simp⟩])
  rw [duke_units_generated_above_threshold ha₁ ha₁₂ hta₁ hta₁₂] at hle
  exact hle (Subgroup.mem_top u)

private lemma dukeEmbed_unit_zpow {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (i : Fin 3) (u : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ) (k : ℤ) :
    dukeEmbeddings a₁ a₂ ha₁ ha₁₂ i
      (((u ^ k : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ) :
        (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) =
      (dukeEmbeddings a₁ a₂ ha₁ ha₁₂ i
        ((u : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂)) ^ k :=
  (congrArg (Units.val : ℝˣ → ℝ) (map_zpow
    (Units.map ((dukeEmbeddings a₁ a₂ ha₁ ha₁₂ i).toMonoidHom.comp
      (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra.val.toMonoidHom)) u k)).trans
    (Units.val_zpow_eq_zpow_val _ k)

/-- Characterization of totally positive units (Section 5.4, lines 1320–1321):
$\varepsilon b_1^m b_2^n \in \mathcal{O}^{\times, +}$ iff $\varepsilon = 1$ and $n$ is even. -/
theorem duke_unit_mem_totallyPosOrderUnits_iff {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    {ε : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ}
    (hε : ε ∈ ({1, -1} : Set (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ)) (m n : ℤ) :
    ε * dukeUnit1 a₁ a₂ ha₁ ha₁₂ ^ m * dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ n ∈
      totallyPosOrderUnits (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeOrder a₁ a₂ ha₁ ha₁₂) ↔
      ε = 1 ∧ Even n := by
  let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
  let b₁ := dukeUnit1 a₁ a₂ ha₁ ha₁₂; let b₂ := dukeUnit2 a₁ a₂ ha₁ ha₁₂
  have hb₁_pos (i : Fin 3) : 0 < (σ i ((b₁ : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) :
      DukeField a₁ a₂ ha₁ ha₁₂)) ^ m := zpow_pos (dukeUnit1_embed_pos ha₁ ha₁₂ i) m
  obtain ⟨hs0, hs1, hs2⟩ := dukeUnit2_embed_signs ha₁ ha₁₂
  rw [mem_totallyPosOrderUnits_iff]
  refine ⟨fun hpos ↦ ?_, fun ⟨hε1, k, hnk⟩ i ↦ ?_⟩
  · have hε1 : ε = 1 := by
      rcases hε with rfl | rfl; · rfl
      · have h2 := hpos 2; simp only [Units.val_mul, Subalgebra.coe_mul, map_mul,
          dukeEmbed_unit_zpow, Units.val_neg, Units.val_one, OneMemClass.coe_one,
          NegMemClass.coe_neg, map_neg, map_one] at h2; nlinarith [hb₁_pos 2, zpow_pos hs2 n]
    refine ⟨hε1, ?_⟩; subst hε1; by_contra hodd
    rcases Int.not_even_iff_odd.mp hodd with ⟨k, rfl⟩; have h0 := hpos 0
    simp only [one_mul, Units.val_mul, Subalgebra.coe_mul, map_mul, dukeEmbed_unit_zpow] at h0
    have hpow_neg : (σ 0 (b₂ : DukeField a₁ a₂ ha₁ ha₁₂)) ^ (2 * k + 1) < 0 := by
      rw [zpow_add₀ hs0.ne, zpow_one, mul_comm 2 k, _root_.zpow_mul]
      exact mul_neg_of_pos_of_neg (by exact_mod_cast sq_pos_of_ne_zero (zpow_ne_zero k hs0.ne)) hs0
    nlinarith [hb₁_pos 0]
  · subst hε1 hnk; simp only [one_mul, Units.val_mul, Subalgebra.coe_mul, map_mul,
      dukeEmbed_unit_zpow]
    have hne : σ i (b₂ : DukeField a₁ a₂ ha₁ ha₁₂) ≠ 0 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
        [exact hs0.ne; exact hs1.ne; exact hs2.ne']
    rw [← two_mul, mul_comm 2 k, _root_.zpow_mul]
    exact mul_pos (hb₁_pos i) (by exact_mod_cast sq_pos_of_ne_zero (zpow_ne_zero k hne))

/-- Above `dukeThreshold`, $(\mathcal{O}^{(a_1, a_2)})^{\times, +} =
\langle \alpha, (\alpha - a_1)^2 \rangle$ (Section 5.4, line 1321). -/
theorem duke_totallyPosOrderUnits_generated_above_threshold {a₁ a₂ : ℤ}
    (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (hta₁ : dukeThreshold < (a₁ : ℝ)) (hta₁₂ : dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ)) :
    Subgroup.closure
      {⟨dukeUnit1 a₁ a₂ ha₁ ha₁₂, dukeUnit1_mem_totallyPosOrderUnits ha₁ ha₁₂⟩,
       ⟨dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ (2 : ℕ), dukeUnit2_sq_mem_totallyPosOrderUnits ha₁ ha₁₂⟩} =
      (⊤ : Subgroup (totallyPosOrderUnits (dukeEmbeddings a₁ a₂ ha₁ ha₁₂)
        (dukeOrder a₁ a₂ ha₁ ha₁₂))) := by
  rw [eq_top_iff]; rintro ⟨u, hu⟩ _
  obtain ⟨ε, hε, m, n, rfl⟩ := exists_duke_unit_repr ha₁ ha₁₂ hta₁ hta₁₂ u
  obtain ⟨rfl, k, rfl⟩ := (duke_unit_mem_totallyPosOrderUnits_iff ha₁ ha₁₂ hε m n).mp hu
  let g₁ : totallyPosOrderUnits (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeOrder a₁ a₂ ha₁ ha₁₂) :=
    ⟨dukeUnit1 a₁ a₂ ha₁ ha₁₂, dukeUnit1_mem_totallyPosOrderUnits ha₁ ha₁₂⟩
  let g₂ : totallyPosOrderUnits (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeOrder a₁ a₂ ha₁ ha₁₂) :=
    ⟨dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ (2 : ℕ), dukeUnit2_sq_mem_totallyPosOrderUnits ha₁ ha₁₂⟩
  rw [show (⟨1 * dukeUnit1 a₁ a₂ ha₁ ha₁₂ ^ m * dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ (k + k), hu⟩ :
      totallyPosOrderUnits (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeOrder a₁ a₂ ha₁ ha₁₂)) =
      g₁ ^ m * g₂ ^ k from Subtype.ext (by
    change 1 * dukeUnit1 a₁ a₂ ha₁ ha₁₂ ^ m * dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ (k + k) =
      dukeUnit1 a₁ a₂ ha₁ ha₁₂ ^ m * (dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ (2 : ℕ)) ^ k
    rw [one_mul, ← two_mul, _root_.zpow_mul]; rfl)]
  exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp [g₁])) m)
    (zpow_mem (Subgroup.subset_closure (by simp [g₂])) k)

end Papers.arxiv_2502_12754
