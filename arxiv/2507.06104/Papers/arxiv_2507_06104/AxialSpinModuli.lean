module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Gabriele Peluso, "Moduli
   space of spin connections on three-dimensional homogeneous spaces", arXiv:2507.06104 (v1),
   https://arxiv.org/abs/2507.06104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Circle.MapDegree
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.LocallyConstant.Basic
public import Papers.arxiv_2507_06104.AxialConnections
public import Papers.arxiv_2507_06104.IsotropicGroup
public import TauCeti.RepresentationTheory.SU2.Weyl.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.RepresentationTheory.SU2.TorusConjugacy

/-!
# Axial Homogeneous SU(2) Moduli Space, Weyl Errata, and Sharp Classification (Proposition 4.3)

Formalizes the axial homogeneous `SU(2)` moduli spaces `ℳ^{ax}_±` (`paper.tex`, lines 419–474,
Eq. 9 and Proposition 4.3) of Matteo Bruno and Gabriele Peluso, *"Moduli space of spin connections
on three-dimensional homogeneous spaces"* (`arXiv:2507.06104v1`), together with the standard-Lean
counterexamples and sharp repairs for the two Weyl-group discrepancies in Section 4, under standard
Lean axioms.

## Main declarations

* `axialSU2Lift`, `axialSU2Lift_conj_weylElement`, `not_injective_axialSU2Lift_quotient`:
  the maximal-torus homomorphisms `μ_d : Circle →ₜ* SU(2)` (`z ↦ diag(z^d, z^{-d})`) and the
  counterexample showing that `weylElement ∈ SU(2)` conjugates `μ_d` to `μ_{-d}`, refuting the
  claim (`paper.tex`, line 433) that `d ∈ ℤ` indexes distinguishable `SU(2)`-conjugacy classes.
* `existsUnique_su2_conj_axialSU2Lift_nat`, `axialDegreeNat`, `axialSU2ConjugacyEquivNat`,
  `isLocallyConstant_axialDegreeNat`, `continuous_axialDegreeNat`: sharp classification
  `Hom_cts(U(1), SU(2)) / SU(2) ≃ ℕ` and local constancy of the non-negative spin degree in the
  compact-open topology.
* `axialContinuousSU2ModuliHomeomorph`, `axialPosNegSU2ModuliHomeomorph`,
  `axialSU2ModuliConnectedComponentsEquivNat`: global homeomorphism
  `ℳ^{ax}_+ ≃ₜ ℝ_{≥ 0} ⊕ (ℕ_{≥ 1} × ℝ)`, homeomorphism `ℳ^{ax}_- ≃ₜ ℳ^{ax}_+`, and bijection
  `π₀(ℳ^{ax}_+) ≃ ℕ`.
* `not_nonempty_nonneg_homeomorph_real`,
  `not_forall_connectedComponent_axialSU2Moduli_homeomorph_real`,
  `connectedComponent_axialSU2Moduli_homeomorph_real_of_pos`,
  `axialPosSectorHomeomorph`: refutation of literal Proposition 4.3 at the trivial-lift (`n = 0`)
  component `ℝ_{≥ 0} ≄ₜ ℝ`, together with the sharp repaired theorem that every positive-degree
  (`n ≥ 1`, i.e. nontrivial spin lift `μ ≠ 1`) connected component is homeomorphic (and smoothly
  diffeomorphic) to `ℝ`.
* `not_nonempty_axialModuli_homeomorph_su2Moduli`: non-homeomorphism `𝒜^{ax}/𝒢^{ax} ≄ₜ ℳ^{ax}_+`
  (`paper.tex`, line 473).

## Source correspondence

`arXiv:2507.06104v1`, Section 4 (`paper.tex`, lines 419–474):
Eq. (4.3), Proposition 4.3, and the comparison between `𝒜^{ax}/𝒢^{ax}` and `ℳ^{ax}_±`.
1. **`paper.tex`, line 433 (`Hom(U(1), SU(2)) / SU(2)`)**: The paper states that `μ_n` with
   `n ∈ ℤ` represent distinguishable `SU(2)`-conjugacy classes. In fact, conjugation by the
   Weyl quarter-turn `TauCeti.SU2.weylElement = !![0, -1; 1, 0] ∈ SU(2)` sends `μ_n` to `μ_{-n}`
   (`axialSU2Lift_conj_weylElement`, `not_injective_axialSU2Lift_quotient`), so the conjugacy
   classes are canonically indexed by `ℕ` (`axialSU2ConjugacyEquivNat`), not `ℤ`.
2. **`paper.tex`, lines 435–471 (Proposition 4.3 at `n = 0`)**: For `n ≥ 1`, the Weyl action
   identifies `(n, c)` with `(-n, -c)`, so each `n ≥ 1` conjugacy class indeed contributes a
   connected component homeomorphic (and diffeomorphic) to `ℝ`
   (`connectedComponent_axialSU2Moduli_homeomorph_real_of_pos`). At the Weyl-fixed trivial lift
   `n = 0` (`μ_0 = 1`), however, `R(0) = I₃`, so equivariant `Λ` form a `3`-dimensional space
   (`ℝ³` in column `0`) modulo `Ad(SU(2)) = SO(3)`, giving the half-line `ℝ_{≥ 0}` rather than
   `ℝ` (`connectedComponentZeroHomeomorphNonneg`,
   `not_forall_connectedComponent_axialSU2Moduli_homeomorph_real`). See
   `Papers/arxiv_2507_06104/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_06104

open Complex Function Matrix Real Set Topology TauCeti

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-! ### 1. Torus Lifts `μ_d : U(1) →ₜ* SU(2)`, Weyl Conjugacy, and Compact-Open Degree -/

/-- Standard torus homomorphism `μ_d : Circle →ₜ* SU(2)` sending `z ↦ diag(z^d, z^{-d})`
(`paper.tex`, Eq. 9 corresponds to `d = -n`). -/
def axialSU2Lift (d : ℤ) : ContinuousMonoidHom Circle TauCeti.SU2 where
  toFun z := TauCeti.SU2.torusHom (z ^ d)
  map_one' := by simp
  map_mul' z₁ z₂ := by rw [mul_zpow, map_mul]
  continuous_toFun := TauCeti.SU2.continuous_torusHom.comp (continuous_zpow d)

@[simp]
theorem axialSU2Lift_apply (d : ℤ) (z : Circle) :
    axialSU2Lift d z = TauCeti.SU2.torusHom (z ^ d) :=
  (rfl)

@[simp]
theorem axialSU2Lift_zero : axialSU2Lift 0 = 1 := by
  ext z; simp [axialSU2Lift]

private lemma continuousMonoidHom_one_apply (z : Circle) :
    (1 : ContinuousMonoidHom Circle TauCeti.SU2) z = 1 :=
  rfl

/-- Conjugating `axialSU2Lift d` by `TauCeti.SU2.weylElement` yields `axialSU2Lift (-d)`. -/
theorem axialSU2Lift_conj_weylElement (d : ℤ) (z : Circle) :
    TauCeti.SU2.weylElement * axialSU2Lift d z * TauCeti.SU2.weylElement⁻¹ =
      axialSU2Lift (-d) z := by
  rw [axialSU2Lift_apply, TauCeti.SU2.weylElement_conj_torusHom, ← _root_.zpow_neg,
    axialSU2Lift_apply]

/-- `axialSU2Lift 1` and `axialSU2Lift (-1)` are distinct homomorphisms (`z = i`), even though they
are `SU(2)`-conjugate. -/
theorem axialSU2Lift_one_ne_neg_one : axialSU2Lift 1 ≠ axialSU2Lift (-1) := by
  intro h
  have hz := congrArg (fun μ : ContinuousMonoidHom Circle TauCeti.SU2 ↦
    (μ (Circle.exp (Real.pi / 2)) : M2) 0 0) h
  have hL : (axialSU2Lift 1 (Circle.exp (Real.pi / 2)) : M2) 0 0 = Complex.I := by
    rw [axialSU2Lift_apply, zpow_one, TauCeti.SU2.coe_torusHom,
      TauCeti.SU2.torusMatrix_apply_zero_zero, Circle.coe_exp, Complex.exp_mul_I,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    simp
  have hR : (axialSU2Lift (-1) (Circle.exp (Real.pi / 2)) : M2) 0 0 = -Complex.I := by
    rw [axialSU2Lift_apply, _root_.zpow_neg_one, TauCeti.SU2.coe_torusHom,
      TauCeti.SU2.torusMatrix_apply_zero_zero, Circle.coe_inv, Circle.coe_exp,
      Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat]
    simp
  rw [hL, hR] at hz
  have him := congrArg Complex.im hz
  simp at him
  linarith

/-- Conjugation action of `SU(2)` on continuous group homomorphisms `U(1) → SU(2)`. -/
scoped instance instMulActionSU2ContinuousMonoidHomCircle :
    MulAction TauCeti.SU2 (ContinuousMonoidHom Circle TauCeti.SU2) where
  smul g μ :=
    { toFun := fun z ↦ g * μ z * g⁻¹
      map_one' := by simp
      map_mul' := fun z₁ z₂ ↦ by simp [mul_assoc]
      continuous_toFun := (continuous_const.mul (map_continuous μ)).mul continuous_const }
  one_smul μ := ContinuousMonoidHom.ext fun z ↦ by
    change (1 : TauCeti.SU2) * μ z * (1 : TauCeti.SU2)⁻¹ = μ z
    simp
  mul_smul g₁ g₂ μ := ContinuousMonoidHom.ext fun z ↦ by
    change (g₁ * g₂) * μ z * (g₁ * g₂)⁻¹ = g₁ * (g₂ * μ z * g₂⁻¹) * g₁⁻¹
    simp [mul_assoc]

@[simp]
theorem su2_smul_continuousMonoidHom_apply (g : TauCeti.SU2)
    (μ : ContinuousMonoidHom Circle TauCeti.SU2) (z : Circle) :
    (g • μ) z = g * μ z * g⁻¹ :=
  (rfl)

/-- `axialSU2Lift d` and `axialSU2Lift (-d)` define the exact same `SU(2)`-conjugacy class. -/
theorem axialSU2Lift_orbit_eq_neg (d : ℤ) :
    (⟦axialSU2Lift d⟧ :
      MulAction.orbitRel.Quotient TauCeti.SU2 (ContinuousMonoidHom Circle TauCeti.SU2)) =
      ⟦axialSU2Lift (-d)⟧ := by
  apply Quotient.sound
  refine ⟨TauCeti.SU2.weylElement⁻¹, ContinuousMonoidHom.ext fun z ↦ ?_⟩
  rw [su2_smul_continuousMonoidHom_apply]
  calc TauCeti.SU2.weylElement⁻¹ * axialSU2Lift (-d) z * TauCeti.SU2.weylElement⁻¹⁻¹
      = TauCeti.SU2.weylElement⁻¹ *
          (TauCeti.SU2.weylElement * axialSU2Lift d z * TauCeti.SU2.weylElement⁻¹) *
          TauCeti.SU2.weylElement := by
        rw [axialSU2Lift_conj_weylElement, inv_inv]
    _ = axialSU2Lift d z := by group

/-- **Counterexample to `ℤ`-indexing (`paper.tex`, line 433)**: the map `d ↦ [μ_d]` from `ℤ` to
`Hom_cts(U(1), SU(2)) / SU(2)` is not injective (`[μ_1] = [μ_{-1}]`). -/
theorem not_injective_axialSU2Lift_quotient :
    ¬ Function.Injective (fun d : ℤ ↦
      (⟦axialSU2Lift d⟧ :
        MulAction.orbitRel.Quotient TauCeti.SU2 (ContinuousMonoidHom Circle TauCeti.SU2))) := by
  intro hinj
  have h : (1 : ℤ) = -1 := hinj (axialSU2Lift_orbit_eq_neg 1)
  omega

/-- Real part of the `2 × 2` matrix trace on `SU(2)`. -/
def trSU2 (g : TauCeti.SU2) : ℝ :=
  (Matrix.trace (g : M2)).re

theorem continuous_trSU2 : Continuous trSU2 := by
  have h00 : Continuous (fun g : TauCeti.SU2 ↦ ((g : M2) 0 0).re) :=
    Complex.continuous_re.comp ((continuous_apply 0).comp
      ((continuous_apply 0).comp continuous_subtype_val))
  have h11 : Continuous (fun g : TauCeti.SU2 ↦ ((g : M2) 1 1).re) :=
    Complex.continuous_re.comp ((continuous_apply 1).comp
      ((continuous_apply 1).comp continuous_subtype_val))
  refine (h00.add h11).congr fun g ↦ ?_
  simp [trSU2, Matrix.trace_fin_two]

theorem trSU2_conj (u g : TauCeti.SU2) : trSU2 (u * g * u⁻¹) = trSU2 g :=
  congrArg Complex.re (TauCeti.SU2.trace_eq_of_isConj (isConj_iff.mpr ⟨u, rfl⟩)).symm

theorem trSU2_axialSU2Lift_exp (d : ℤ) (θ : ℝ) :
    trSU2 (axialSU2Lift d (Circle.exp θ)) = 2 * Real.cos ((d : ℝ) * θ) := by
  have hexp : axialSU2Lift d (Circle.exp θ) = TauCeti.SU2.torusExp ((d : ℝ) * θ) := by
    rw [axialSU2Lift_apply, ← Circle.zpowContinuousMap_apply, Circle.zpowContinuousMap_exp,
      TauCeti.SU2.torusExp_def]
  rw [hexp, trSU2, TauCeti.SU2.trace_torusExp, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private lemma abs_sin_pi_div_two_add_nat_mul_pi (k : ℕ) :
    |Real.sin (Real.pi / 2 + (k : ℝ) * Real.pi)| = 1 := by
  induction k with
  | zero => simp [Real.sin_pi_div_two]
  | succ k ih =>
    have hrewrite : Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * Real.pi =
        (Real.pi / 2 + (k : ℝ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [hrewrite, Real.sin_add_pi, abs_neg, ih]

private lemma half_le_sin_of_mem_pi_div_six {x : ℝ}
    (hlo : Real.pi / 6 ≤ x) (hhi : x ≤ 5 * Real.pi / 6) :
    1 / 2 ≤ Real.sin x := by
  by_cases hx : x ≤ Real.pi / 2
  · rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx hlo
  · push Not at hx
    rw [← Real.sin_pi_sub x, ← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)

/-- Uniform trace separation: for any two distinct non-negative degrees `n ≠ m`, there exists a
point `z : Circle` at which `|trSU2 (axialSU2Lift m z) - trSU2 (axialSU2Lift n z)| ≥ 2`. -/
theorem exists_circle_abs_trSU2_sub_ge_two {n m : ℕ} (hnm : n ≠ m) :
    ∃ z : Circle, 2 ≤ |trSU2 (axialSU2Lift (m : ℤ) z) - trSU2 (axialSU2Lift (n : ℤ) z)| := by
  suffices hlt : ∀ {a b : ℕ}, a < b →
      ∃ z : Circle, 2 ≤ |trSU2 (axialSU2Lift (b : ℤ) z) - trSU2 (axialSU2Lift (a : ℤ) z)| by
    rcases lt_or_gt_of_ne hnm with h | h
    · exact hlt h
    · obtain ⟨z, hz⟩ := hlt h
      exact ⟨z, by rwa [abs_sub_comm]⟩
  intro a b hab
  let S : ℕ := b + a
  let d : ℕ := b - a
  have hS_pos : 0 < S := by omega
  have hd_pos : 0 < d := by omega
  have hd_le_S : d ≤ S := by omega
  let k : ℕ := (S + 2 * d) / (4 * d)
  let r : ℕ := (S + 2 * d) % (4 * d)
  have hdiv : 4 * d * k + r = S + 2 * d := Nat.div_add_mod (S + 2 * d) (4 * d)
  have hr : r < 4 * d := Nat.mod_lt (S + 2 * d) (by omega)
  have hN_lo : S ≤ 2 * (2 * k + 1) * d := by nlinarith
  have hN_hi : 2 * (2 * k + 1) * d ≤ 3 * S := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk]; omega
    · nlinarith
  let N : ℕ := 2 * k + 1
  let θ : ℝ := (N : ℝ) * Real.pi / (S : ℝ)
  refine ⟨Circle.exp θ, ?_⟩
  rw [trSU2_axialSU2Lift_exp, trSU2_axialSU2Lift_exp]
  have hS_real_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hS_ne : (S : ℝ) ≠ 0 := ne_of_gt hS_real_pos
  let A : ℝ := ((S : ℝ) / 2) * θ
  let B : ℝ := ((d : ℝ) / 2) * θ
  have hb_eq : ((b : ℤ) : ℝ) * θ = A + B := by
    have hba : (b : ℝ) = ((S : ℝ) + (d : ℝ)) / 2 := by
      have hb1 : (b : ℝ) - (a : ℝ) = (d : ℝ) := (Nat.cast_sub (le_of_lt hab)).symm
      have hb2 : (b : ℝ) + (a : ℝ) = (S : ℝ) := (Nat.cast_add b a).symm
      linarith
    push_cast; rw [hba]; dsimp only [A, B]; ring
  have ha_eq : ((a : ℤ) : ℝ) * θ = A - B := by
    have haa : (a : ℝ) = ((S : ℝ) - (d : ℝ)) / 2 := by
      have hb1 : (b : ℝ) - (a : ℝ) = (d : ℝ) := (Nat.cast_sub (le_of_lt hab)).symm
      have hb2 : (b : ℝ) + (a : ℝ) = (S : ℝ) := (Nat.cast_add b a).symm
      linarith
    push_cast; rw [haa]; dsimp only [A, B]; ring
  rw [hb_eq, ha_eq, show 2 * Real.cos (A + B) - 2 * Real.cos (A - B) =
      -(4 * Real.sin A * Real.sin B) from by rw [Real.cos_add, Real.cos_sub]; ring,
    abs_neg, abs_mul, abs_mul, show |(4 : ℝ)| = 4 from by norm_num]
  have hA_val : A = Real.pi / 2 + (k : ℝ) * Real.pi := by
    dsimp only [A, θ, N]
    field_simp [hS_ne]
    push_cast; ring
  have hsinA : |Real.sin A| = 1 := by
    rw [hA_val]; exact abs_sin_pi_div_two_add_nat_mul_pi k
  have hN_lo_r : (S : ℝ) ≤ 2 * (N : ℝ) * (d : ℝ) := by
    have : S ≤ 2 * N * d := hN_lo
    exact_mod_cast this
  have hN_hi_r : 2 * (N : ℝ) * (d : ℝ) ≤ 3 * (S : ℝ) := by
    have : 2 * N * d ≤ 3 * S := hN_hi
    exact_mod_cast this
  have hB_lo : Real.pi / 6 ≤ B := by
    dsimp only [B, θ]
    have h2 : (d : ℝ) / 2 * ((N : ℝ) * Real.pi / (S : ℝ)) =
        ((2 * (N : ℝ) * (d : ℝ)) * Real.pi) / (4 * (S : ℝ)) := by
      field_simp [hS_ne]; ring
    rw [h2, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6) (by positivity)]
    nlinarith [Real.pi_pos]
  have hB_hi : B ≤ 5 * Real.pi / 6 := by
    dsimp only [B, θ]
    have h2 : (d : ℝ) / 2 * ((N : ℝ) * Real.pi / (S : ℝ)) =
        ((2 * (N : ℝ) * (d : ℝ)) * Real.pi) / (4 * (S : ℝ)) := by
      field_simp [hS_ne]; ring
    rw [h2, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
    nlinarith [Real.pi_pos]
  have hsinB : 1 / 2 ≤ |Real.sin B| :=
    le_trans (half_le_sin_of_mem_pi_div_six hB_lo hB_hi) (le_abs_self _)
  rw [hsinA, mul_one]
  linarith

/-- Every continuous homomorphism `μ : Circle →ₜ* SU(2)` is `SU(2)`-conjugate to
`axialSU2Lift (n : ℤ)` for a unique natural number `n : ℕ`. -/
theorem existsUnique_su2_conj_axialSU2Lift_nat
    (μ : ContinuousMonoidHom Circle TauCeti.SU2) :
    ∃! n : ℕ, ∃ u : TauCeti.SU2, ∀ z : Circle, u * μ z * u⁻¹ = axialSU2Lift (n : ℤ) z := by
  have hex : ∃ n : ℕ, ∃ u : TauCeti.SU2, ∀ z : Circle,
      u * μ z * u⁻¹ = axialSU2Lift (n : ℤ) z := by
    by_cases hcentral : ∀ w : Circle, (μ w : M2) = 1 ∨ (μ w : M2) = -1
    · refine ⟨0, 1, fun z ↦ ?_⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      let w := Circle.exp (θ / 2)
      have hw2 : w * w = Circle.exp θ := by
        rw [← Circle.exp_add, add_halves]
      have hμz : (μ (Circle.exp θ) : M2) = 1 := by
        rw [← hw2, map_mul, Submonoid.coe_mul]
        rcases hcentral w with hw | hw <;> rw [hw] <;> simp
      rw [one_mul, inv_one, mul_one, Nat.cast_zero, axialSU2Lift_zero,
        continuousMonoidHom_one_apply]
      exact Subtype.ext hμz
    · push Not at hcentral
      obtain ⟨z₁, hz₁_pos, hz₁_neg⟩ := hcentral
      obtain ⟨u₁, hu₁⟩ := TauCeti.SU2.exists_conj_mem_torus (μ z₁)
      obtain ⟨w₁, hw₁⟩ := TauCeti.SU2.mem_torus_iff_exists_torusHom.mp hu₁
      have hw₁_sq : (w₁ : ℂ) ^ 2 ≠ 1 := by
        intro hsq
        rcases sq_eq_one_iff.mp hsq with hw | hw
        · have h1 : w₁ = 1 := Circle.ext hw
          rw [h1, map_one] at hw₁
          have hμ1 : μ z₁ = 1 := by
            have := congrArg (fun x ↦ u₁⁻¹ * x * u₁) hw₁.symm
            simpa [mul_assoc] using this
          exact hz₁_pos (congrArg Subtype.val hμ1)
        · have hneg1 : w₁ = -1 := Circle.ext hw
          rw [hneg1] at hw₁
          have htor : (TauCeti.SU2.torusHom (-1) : M2) = -1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.SU2.coe_torusHom]
          have hconj_m := congrArg (fun x : TauCeti.SU2 ↦
            ((u₁⁻¹ : TauCeti.SU2) : M2) * (x : M2) * (u₁ : M2)) hw₁.symm
          have hu_inv : ((u₁⁻¹ : TauCeti.SU2) : M2) * (u₁ : M2) = 1 :=
            congrArg Subtype.val (inv_mul_cancel u₁)
          have hμ_m : (μ z₁ : M2) = -1 := by
            have hL : ((u₁⁻¹ : TauCeti.SU2) : M2) * ((u₁ * μ z₁ * u₁⁻¹ : TauCeti.SU2) : M2) *
                (u₁ : M2) = (μ z₁ : M2) := by
              have hgrp : u₁⁻¹ * (u₁ * μ z₁ * u₁⁻¹) * u₁ = μ z₁ := by group
              simpa only [Submonoid.coe_mul] using congrArg Subtype.val hgrp
            have hR : ((u₁⁻¹ : TauCeti.SU2) : M2) * (TauCeti.SU2.torusHom (-1) : M2) *
                (u₁ : M2) = -1 := by
              rw [htor, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hu_inv]
            exact hL.symm.trans (hconj_m.trans hR)
          exact hz₁_neg hμ_m
      have hmem_torus (z : Circle) : u₁ * μ z * u₁⁻¹ ∈ TauCeti.SU2.torus := by
        refine TauCeti.SU2.mem_torus_of_commute_torusHom hw₁_sq ?_
        rw [hw₁]
        have hcomm : μ z₁ * μ z = μ z * μ z₁ := by rw [← map_mul, ← map_mul, mul_comm]
        calc (u₁ * μ z₁ * u₁⁻¹) * (u₁ * μ z * u₁⁻¹)
            = u₁ * (μ z₁ * μ z) * u₁⁻¹ := by group
          _ = u₁ * (μ z * μ z₁) * u₁⁻¹ := by rw [hcomm]
          _ = (u₁ * μ z * u₁⁻¹) * (u₁ * μ z₁ * u₁⁻¹) := by group
      let χ : ContinuousMonoidHom Circle Circle :=
        { toFun := fun z ↦ TauCeti.SU2.torusContinuousMulEquiv.symm ⟨u₁ * μ z * u₁⁻¹, hmem_torus z⟩
          map_one' := by
            apply TauCeti.SU2.torusContinuousMulEquiv.injective
            rw [TauCeti.SU2.torusContinuousMulEquiv.apply_symm_apply,
              map_one (f := TauCeti.SU2.torusContinuousMulEquiv)]
            apply Subtype.ext
            simp
          map_mul' := fun a b ↦ by
            apply TauCeti.SU2.torusContinuousMulEquiv.injective
            rw [TauCeti.SU2.torusContinuousMulEquiv.apply_symm_apply,
              map_mul (f := TauCeti.SU2.torusContinuousMulEquiv),
              TauCeti.SU2.torusContinuousMulEquiv.apply_symm_apply,
              TauCeti.SU2.torusContinuousMulEquiv.apply_symm_apply]
            apply Subtype.ext
            simp [mul_assoc]
          continuous_toFun :=
            TauCeti.SU2.torusContinuousMulEquiv.symm.continuous.comp
              (Continuous.subtype_mk
                ((continuous_const.mul (map_continuous μ)).mul continuous_const) _) }
      obtain ⟨d, hd, _⟩ := Circle.existsUnique_zpowContinuousMonoidHom χ
      have hconj_d (z : Circle) : u₁ * μ z * u₁⁻¹ = axialSU2Lift d z := by
        have h1 := TauCeti.SU2.torusHom_torusContinuousMulEquiv_symm
          ⟨u₁ * μ z * u₁⁻¹, hmem_torus z⟩
        change TauCeti.SU2.torusHom (χ z) = u₁ * μ z * u₁⁻¹ at h1
        rw [← hd, Circle.zpowContinuousMonoidHom_apply] at h1
        exact h1.symm
      by_cases hd0 : 0 ≤ d
      · refine ⟨d.toNat, u₁, fun z ↦ ?_⟩
        rw [Int.toNat_of_nonneg hd0]
        exact hconj_d z
      · push Not at hd0
        refine ⟨(-d).toNat, TauCeti.SU2.weylElement * u₁, fun z ↦ ?_⟩
        rw [Int.toNat_of_nonneg (by omega)]
        calc (TauCeti.SU2.weylElement * u₁) * μ z * (TauCeti.SU2.weylElement * u₁)⁻¹
            = TauCeti.SU2.weylElement * (u₁ * μ z * u₁⁻¹) * TauCeti.SU2.weylElement⁻¹ := by group
          _ = TauCeti.SU2.weylElement * axialSU2Lift d z * TauCeti.SU2.weylElement⁻¹ := by
              rw [hconj_d z]
          _ = axialSU2Lift (-d) z := axialSU2Lift_conj_weylElement d z
  obtain ⟨n, hn⟩ := hex
  refine ⟨n, hn, fun m hm ↦ ?_⟩
  by_contra hne
  obtain ⟨u, hu⟩ := hn
  obtain ⟨v, hv⟩ := hm
  obtain ⟨z, hz⟩ := exists_circle_abs_trSU2_sub_ge_two hne
  have htr_eq : trSU2 (axialSU2Lift (m : ℤ) z) = trSU2 (axialSU2Lift (n : ℤ) z) := by
    rw [← hv z, ← hu z, trSU2_conj, trSU2_conj]
  rw [htr_eq, sub_self, abs_zero] at hz
  linarith

/-- Non-negative spin degree `n ∈ ℕ` classifying `μ : Circle →ₜ* SU(2)` up to `SU(2)`-conjugacy. -/
def axialDegreeNat (μ : ContinuousMonoidHom Circle TauCeti.SU2) : ℕ :=
  (existsUnique_su2_conj_axialSU2Lift_nat μ).choose

theorem exists_su2_conj_axialDegreeNat (μ : ContinuousMonoidHom Circle TauCeti.SU2) :
    ∃ u : TauCeti.SU2, ∀ z : Circle,
      u * μ z * u⁻¹ = axialSU2Lift (axialDegreeNat μ : ℤ) z :=
  (existsUnique_su2_conj_axialSU2Lift_nat μ).choose_spec.1

theorem axialDegreeNat_eq_iff (μ : ContinuousMonoidHom Circle TauCeti.SU2) (n : ℕ) :
    axialDegreeNat μ = n ↔
      ∃ u : TauCeti.SU2, ∀ z : Circle, u * μ z * u⁻¹ = axialSU2Lift (n : ℤ) z :=
  ⟨fun h ↦ h ▸ exists_su2_conj_axialDegreeNat μ,
    fun h ↦ ((existsUnique_su2_conj_axialSU2Lift_nat μ).choose_spec.2 n h).symm⟩

@[simp]
theorem axialDegreeNat_axialSU2Lift_nat (n : ℕ) :
    axialDegreeNat (axialSU2Lift (n : ℤ)) = n :=
  (axialDegreeNat_eq_iff _ n).mpr ⟨1, fun z ↦ by simp⟩

@[simp]
theorem axialDegreeNat_one : axialDegreeNat 1 = 0 := by
  rw [← axialSU2Lift_zero]; exact axialDegreeNat_axialSU2Lift_nat 0

@[simp]
theorem axialDegreeNat_smul (g : TauCeti.SU2) (μ : ContinuousMonoidHom Circle TauCeti.SU2) :
    axialDegreeNat (g • μ) = axialDegreeNat μ := by
  obtain ⟨u, hu⟩ := exists_su2_conj_axialDegreeNat μ
  refine (axialDegreeNat_eq_iff (g • μ) (axialDegreeNat μ)).mpr ⟨u * g⁻¹, fun z ↦ ?_⟩
  rw [su2_smul_continuousMonoidHom_apply]
  calc (u * g⁻¹) * (g * μ z * g⁻¹) * (u * g⁻¹)⁻¹
      = u * μ z * u⁻¹ := by group
    _ = axialSU2Lift (axialDegreeNat μ : ℤ) z := hu z

theorem axialDegreeNat_eq_zero_iff (μ : ContinuousMonoidHom Circle TauCeti.SU2) :
    axialDegreeNat μ = 0 ↔ μ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ axialDegreeNat_one⟩
  obtain ⟨u, hu⟩ := (axialDegreeNat_eq_iff μ 0).mp h
  refine ContinuousMonoidHom.ext fun z ↦ ?_
  have hz := hu z
  rw [Nat.cast_zero, axialSU2Lift_zero, continuousMonoidHom_one_apply] at hz
  rw [continuousMonoidHom_one_apply]
  have h1 := congrArg (fun x ↦ u⁻¹ * x * u) hz
  simpa [mul_assoc] using h1

/-- **Sharp classification of axial spin lifts**: `SU(2)`-conjugacy classes of continuous
homomorphisms `Circle →ₜ* SU(2)` are in canonical bijection with `ℕ` (repairing `ℤ` in `paper.tex`,
line 433). -/
def axialSU2ConjugacyEquivNat :
    MulAction.orbitRel.Quotient TauCeti.SU2 (ContinuousMonoidHom Circle TauCeti.SU2) ≃ ℕ where
  toFun := Quotient.lift axialDegreeNat fun _ _ ⟨g, hg⟩ ↦ hg ▸ axialDegreeNat_smul g _
  invFun n := ⟦axialSU2Lift (n : ℤ)⟧
  left_inv q := Quotient.inductionOn' q fun μ ↦ by
    obtain ⟨u, hu⟩ := exists_su2_conj_axialDegreeNat μ
    apply Quotient.sound
    exact ⟨u, ContinuousMonoidHom.ext fun z ↦ hu z⟩
  right_inv n := axialDegreeNat_axialSU2Lift_nat n

/-- `axialDegreeNat` is locally constant in the compact-open topology on
`ContinuousMonoidHom Circle TauCeti.SU2`. -/
theorem isLocallyConstant_axialDegreeNat : IsLocallyConstant axialDegreeNat := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro μ₀
  let trMap : C(TauCeti.SU2, ℝ) := ⟨trSU2, continuous_trSU2⟩
  let φ : ContinuousMonoidHom Circle TauCeti.SU2 → C(Circle, ℝ) :=
    fun μ ↦ trMap.comp μ.toContinuousMap - trMap.comp μ₀.toContinuousMap
  have hφ : Continuous φ :=
    ((ContinuousMap.continuous_postcomp trMap).comp
      (ContinuousMonoidHom.isInducing_toContinuousMap Circle TauCeti.SU2).continuous).sub
      continuous_const
  let U : Set (ContinuousMonoidHom Circle TauCeti.SU2) :=
    φ ⁻¹' {f : C(Circle, ℝ) | Set.range f ⊆ Set.Ioo (-1 : ℝ) 1}
  have hU_open : IsOpen U :=
    (ContinuousMap.isOpen_setOfPred_range_subset isOpen_Ioo).preimage hφ
  have hμ₀_mem : μ₀ ∈ U := by
    change Set.range (φ μ₀) ⊆ Set.Ioo (-1 : ℝ) 1
    rintro _ ⟨z, rfl⟩
    simp [φ, trMap]
  filter_upwards [hU_open.mem_nhds hμ₀_mem] with μ hμ
  by_contra hne
  obtain ⟨u, hu⟩ := exists_su2_conj_axialDegreeNat μ
  obtain ⟨u₀, hu₀⟩ := exists_su2_conj_axialDegreeNat μ₀
  obtain ⟨z, hz⟩ := exists_circle_abs_trSU2_sub_ge_two (Ne.symm hne)
  have htr1 : trSU2 (axialSU2Lift (axialDegreeNat μ : ℤ) z) = trSU2 (μ z) := by
    rw [← hu z, trSU2_conj]
  have htr0 : trSU2 (axialSU2Lift (axialDegreeNat μ₀ : ℤ) z) = trSU2 (μ₀ z) := by
    rw [← hu₀ z, trSU2_conj]
  rw [htr1, htr0] at hz
  have hmem : (φ μ) z ∈ Set.Ioo (-1 : ℝ) 1 := hμ ⟨z, rfl⟩
  have habs : |trSU2 (μ z) - trSU2 (μ₀ z)| < 1 := abs_lt.mpr hmem
  linarith

/-- Continuity of `axialDegreeNat` into `ℕ`. -/
theorem continuous_axialDegreeNat : Continuous axialDegreeNat :=
  isLocallyConstant_axialDegreeNat.continuous

/-! ### 2. Wang Equivariance, Normal Forms, and Analytic Invariant Coordinates -/

private lemma toSO3_eq_one_of_sq_eq_one {g : TauCeti.SU2} (hg : g * g = 1) :
    TauCeti.SU2.toSO3 g = 1 := by
  obtain ⟨w, hw⟩ := TauCeti.SU2.exists_isConj_torusHom g
  obtain ⟨u, hu⟩ := isConj_iff.mp hw
  have hw2 : TauCeti.SU2.torusHom (w * w) = 1 := by
    rw [map_mul, ← hu]
    calc (u * g * u⁻¹) * (u * g * u⁻¹)
        = u * (g * g) * u⁻¹ := by group
      _ = 1 := by rw [hg]; simp
  have hww : w * w = 1 := TauCeti.SU2.torusHom_injective (hw2.trans (map_one _).symm)
  have hwc : (w : ℂ) ^ 2 = 1 := by
    have := congrArg (fun x : Circle ↦ (x : ℂ)) hww
    simpa [sq] using this
  rw [TauCeti.SU2.toSO3_eq_one_iff]
  rcases sq_eq_one_iff.mp hwc with h1 | h1
  · left
    have hw_eq : w = 1 := Circle.ext h1
    rw [hw_eq, map_one] at hu
    have hg_eq : g = 1 := by
      calc g = u⁻¹ * (u * g * u⁻¹) * u := by group
        _ = 1 := by rw [hu]; group
    rw [hg_eq]; rfl
  · right
    have hw_eq : w = -1 := Circle.ext h1
    rw [hw_eq] at hu
    have htor : (TauCeti.SU2.torusHom (-1) : M2) = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.SU2.coe_torusHom]
    have hgrp : g = u⁻¹ * (u * g * u⁻¹) * u := by group
    have hmat := congrArg Subtype.val hgrp
    rw [hu, Submonoid.coe_mul, Submonoid.coe_mul, htor, Matrix.mul_neg, Matrix.mul_one,
      Matrix.neg_mul, show ((u⁻¹ : TauCeti.SU2) : M2) * (u : M2) = 1 from
        congrArg Subtype.val (inv_mul_cancel u)] at hmat
    exact hmat

private lemma axialPair_matrix_equivariant
    (p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom) (z : Circle) :
    su2VecToSo3MatCLE p.Λ * (axialIsoPos z : M3) =
      (TauCeti.SU2.toSO3 (p.μ z) : M3) * su2VecToSo3MatCLE p.Λ := by
  have h := su2VecToSo3MatCLE_comp_toLin' p.Λ (axialIsoPos.toMonoidHom z : M3)
  rw [show (axialIsoPos.toMonoidHom z : M3) = (axialIsoPos z : M3) from rfl] at h
  rw [← h, ← su2VecToSo3MatCLE_adjoint]
  refine congrArg su2VecToSo3MatCLE (LinearMap.ext fun v ↦ ?_)
  rw [LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.comp_apply, su2AdjointLM_apply]
  exact p.equivariant z v

private lemma axialPair_col_one_two_zero
    (p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom) (i : Fin 3) :
    su2VecToSo3MatCLE p.Λ i 1 = 0 ∧ su2VecToSo3MatCLE p.Λ i 2 = 0 := by
  have hsq : p.μ (-1) * p.μ (-1) = 1 := by
    rw [← map_mul, show (-1 : Circle) * (-1 : Circle) = 1 from by ext; simp, map_one]
  have hso : TauCeti.SU2.toSO3 (p.μ (-1)) = 1 := toSO3_eq_one_of_sq_eq_one hsq
  have heq := axialPair_matrix_equivariant p (-1)
  rw [hso, OneMemClass.coe_one, Matrix.one_mul, coe_axialIsoPos] at heq
  have hneg : ((-1 : Circle) : ℂ) = -1 := rfl
  have h1 := congrFun (congrFun heq i) 1
  have h2 := congrFun (congrFun heq i) 2
  simp [hneg, Matrix.mul_apply, Fin.sum_univ_three] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma axialPair_col_zero_of_axialSU2Lift_pos {n : ℕ} (hn : 1 ≤ n)
    (p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom)
    (hμ : p.μ = axialSU2Lift (n : ℤ)) :
    ∃ c : ℝ, su2VecToSo3MatCLE p.Λ = !![0, 0, 0; 0, 0, 0; c, 0, 0] := by
  let M := su2VecToSo3MatCLE p.Λ
  have hcols := axialPair_col_one_two_zero p
  let z : Circle := Circle.exp (Real.pi / (4 * (n : ℝ)))
  have hzn : (z ^ (n : ℤ) : Circle) = Circle.exp (Real.pi / 4) := by
    rw [← Circle.zpowContinuousMap_apply, Circle.zpowContinuousMap_exp]
    congr 1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn_ne]
  have hz_sq : (((z ^ (n : ℤ) : Circle) : ℂ) ^ 2) = Complex.I := by
    rw [hzn, sq, ← Circle.coe_mul, ← Circle.exp_add,
      show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 from by ring, Circle.coe_exp,
      Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat]
    simp
  have heq := axialPair_matrix_equivariant p z
  rw [hμ, axialSU2Lift_apply, TauCeti.SU2.coe_toSO3_torusHom, hz_sq] at heq
  have hLHS : M * (axialIsoPos z : M3) = M := by
    ext i j
    have hc1 := (hcols i).1
    have hc2 := (hcols i).2
    fin_cases j <;> simp [M, coe_axialIsoPos, Matrix.mul_apply, Fin.sum_univ_three, hc1, hc2]
  rw [hLHS] at heq
  have h00 := congrFun (congrFun heq 0) 0
  have h10 := congrFun (congrFun heq 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h00 h10
  have hm00 : M 0 0 = 0 := by linarith
  have hm10 : M 1 0 = 0 := by linarith
  refine ⟨M 2 0, ?_⟩
  change M = !![0, 0, 0; 0, 0, 0; M 2 0, 0, 0]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using hm00
  · simpa using (hcols 0).1
  · simpa using (hcols 0).2
  · simpa using hm10
  · simpa using (hcols 1).1
  · simpa using (hcols 1).2
  · simp
  · simpa using (hcols 2).1
  · simpa using (hcols 2).2

private lemma exists_so3_mulVec_eq_single_two_sqrt (v : Fin 3 → ℝ) :
    ∃ O : SO3, (O : M3) *ᵥ v = ![0, 0, Real.sqrt (v ⬝ᵥ v)] := by
  let r₀₁ : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
  have hO₁ : ∃ O₁ : SO3, (O₁ : M3) *ᵥ v = ![0, r₀₁, v 2] := by
    by_cases hr₀₁ : r₀₁ = 0
    · have hv01 : v 0 ^ 2 + v 1 ^ 2 = 0 := by
        have hnn : 0 ≤ v 0 ^ 2 + v 1 ^ 2 := by positivity
        exact (Real.sqrt_eq_zero hnn).mp hr₀₁
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      refine ⟨1, ?_⟩
      ext i; fin_cases i <;> simp [hv0, hv1, hr₀₁]
    · have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
        by_contra hle; push Not at hle
        have hz : v 0 ^ 2 + v 1 ^ 2 = 0 := le_antisymm hle (by positivity)
        exact hr₀₁ (by simp [r₀₁, hz])
      have hsq : r₀₁ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
      let u : Circle := ⟨⟨v 1 / r₀₁, -(v 0 / r₀₁)⟩, mem_sphere_zero_iff_norm.mpr (by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        dsimp only
        have h1 : (v 1 / r₀₁) ^ 2 + (-(v 0 / r₀₁)) ^ 2 = 1 := by
          field_simp [hr₀₁]; linarith
        rw [h1, Real.sqrt_one])⟩
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective u
      let z : Circle := Circle.exp (θ / 2)
      have hz2 : ((z : ℂ) ^ 2) = (u : ℂ) := by
        rw [sq, ← Circle.coe_mul, ← Circle.exp_add, add_halves, hθ]
      refine ⟨TauCeti.SU2.toSO3 (TauCeti.SU2.torusHom z), ?_⟩
      rw [TauCeti.SU2.coe_toSO3_torusHom, hz2]
      ext i; fin_cases i
      · simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      · simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        field_simp [hr₀₁]; linarith
      · simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨O₁, hO₁⟩ := hO₁
  let r : ℝ := Real.sqrt (r₀₁ ^ 2 + v 2 ^ 2)
  have hr_eq : r = Real.sqrt (v ⬝ᵥ v) := by
    have hsq01 : r₀₁ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt (by positivity)
    dsimp only [r]
    congr 1
    rw [hsq01]
    simp [dotProduct, Fin.sum_univ_three, sq]
  have hO₂ : ∃ O₂ : SO3, (O₂ : M3) *ᵥ ![0, r₀₁, v 2] = ![0, 0, r] := by
    by_cases hr : r = 0
    · have hsum0 : r₀₁ ^ 2 + v 2 ^ 2 = 0 :=
        (Real.sqrt_eq_zero (by positivity)).mp hr
      have hr0 : r₀₁ = 0 := by nlinarith [sq_nonneg r₀₁, sq_nonneg (v 2)]
      have hv2 : v 2 = 0 := by nlinarith [sq_nonneg r₀₁, sq_nonneg (v 2)]
      refine ⟨1, ?_⟩
      ext i; fin_cases i <;> simp [hr0, hv2, hr]
    · have hpos : 0 < r₀₁ ^ 2 + v 2 ^ 2 := by
        by_contra hle; push Not at hle
        exact hr (by simp [r, le_antisymm hle (by positivity)])
      have hsq : r ^ 2 = r₀₁ ^ 2 + v 2 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
      let w : Circle := ⟨⟨v 2 / r, r₀₁ / r⟩, mem_sphere_zero_iff_norm.mpr (by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        dsimp only
        have h1 : (v 2 / r) ^ 2 + (r₀₁ / r) ^ 2 = 1 := by
          field_simp [hr]; linarith
        rw [h1, Real.sqrt_one])⟩
      refine ⟨axialIsoPos w, ?_⟩
      rw [coe_axialIsoPos]
      ext i; fin_cases i
      · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        field_simp [hr]; linarith
  obtain ⟨O₂, hO₂⟩ := hO₂
  refine ⟨O₂ * O₁, ?_⟩
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hO₁, hO₂, hr_eq]

/-- Standard model pair `(axialSU2Lift n, !![0, 0, 0; 0, 0, 0; c, 0, 0])` in the `n`-th axial
spin sector. -/
def axialStdPair (n : ℕ) (c : ℝ) :
    ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom where
  μ := axialSU2Lift (n : ℤ)
  Λ := su2VecToSo3MatCLE.symm !![0, 0, 0; 0, 0, 0; c, 0, 0]
  equivariant z v := by
    rw [← su2AdjointLM_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_apply,
      ← LinearMap.comp_apply]
    refine congrArg (fun L : (Fin 3 → ℝ) →ₗ[ℝ] su2LieAlgebra ↦ L v)
      (su2VecToSo3MatCLE.injective ?_)
    rw [su2VecToSo3MatCLE_comp_toLin', su2VecToSo3MatCLE_adjoint,
      su2VecToSo3MatCLE.apply_symm_apply, axialSU2Lift_apply, TauCeti.SU2.coe_toSO3_torusHom]
    change !![0, 0, 0; 0, 0, 0; c, 0, 0] * (axialIsoPos z : M3) = _
    rw [coe_axialIsoPos]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

@[simp]
theorem axialStdPair_μ (n : ℕ) (c : ℝ) :
    (axialStdPair n c).μ = axialSU2Lift (n : ℤ) :=
  (rfl)

theorem continuous_axialStdPair (n : ℕ) : Continuous (axialStdPair n) := by
  rw [ContinuousHomogeneousSU2Pair.isInducing_toProd.continuous_iff]
  have hmat : Continuous (fun c : ℝ ↦ (!![0, 0, 0; 0, 0, 0; c, 0, 0] : M3)) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  refine ((continuous_const (y := axialSU2Lift (n : ℤ))).prodMk hmat).congr fun c ↦ ?_
  simp [axialStdPair]

/-- Unit-axis vector extracted analytically from `p.μ (e^{i π / (2 n)})` via Pauli coordinates. -/
def axialSpinAxis (n : ℕ)
    (p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom) : Fin 3 → ℝ :=
  TauCeti.pauliCoord ((-Complex.I) • (p.μ (Circle.exp (Real.pi / (2 * (n : ℝ)))) : M2))

/-- Analytic `SU(2)`-invariant real coordinate on the `n`-th (`n ≥ 1`) sector of axial homogeneous
`SU(2)` pairs, defined without any choice principles. -/
def axialSpinCoord (n : ℕ)
    (p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom) : ℝ :=
  axialSpinAxis n p ⬝ᵥ fun i ↦ su2VecToSo3MatCLE p.Λ i 0

theorem continuous_axialSpinCoord (n : ℕ) :
    Continuous (axialSpinCoord n) := by
  let z₀ : Circle := Circle.exp (Real.pi / (2 * (n : ℝ)))
  have hμ : Continuous (fun p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom ↦
      ((-Complex.I) • (p.μ z₀ : M2))) :=
    (continuous_subtype_val.comp (ContinuousHomogeneousSU2Pair.continuous_eval_μ z₀)).const_smul
      (-Complex.I)
  have hpauli : Continuous (axialSpinAxis n) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> simp only [axialSpinAxis, TauCeti.pauliCoord_apply]
    · exact Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 1).comp hμ))
    · exact Complex.continuous_im.comp ((continuous_apply 0).comp ((continuous_apply 1).comp hμ))
    · exact Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp hμ))
  have hcol : Continuous (fun p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom ↦
      (fun i : Fin 3 ↦ su2VecToSo3MatCLE p.Λ i 0)) :=
    continuous_pi fun i ↦ (continuous_apply 0).comp
      ((continuous_apply i).comp ContinuousHomogeneousSU2Pair.continuous_su2VecToSo3MatCLE_Λ)
  exact hpauli.dotProduct hcol

theorem axialSpinCoord_smul_std {n : ℕ} (hn : 1 ≤ n) (g : TauCeti.SU2) (c : ℝ) :
    axialSpinCoord n (g • axialStdPair n c) = c := by
  let z₀ : Circle := Circle.exp (Real.pi / (2 * (n : ℝ)))
  have hzn : (z₀ ^ (n : ℤ) : Circle) = Circle.exp (Real.pi / 2) := by
    rw [← Circle.zpowContinuousMap_apply, Circle.zpowContinuousMap_exp]
    congr 1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn_ne]
  have htor : (axialSU2Lift (n : ℤ) z₀ : M2) = Complex.I • TauCeti.pauli ![0, 0, 1] := by
    rw [axialSU2Lift_apply, hzn, TauCeti.SU2.coe_torusHom]
    have hexp : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
      rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat]
      simp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [TauCeti.SU2.torusMatrix_apply_zero_zero, TauCeti.SU2.torusMatrix_apply_one_one,
        TauCeti.SU2.torusMatrix_apply_zero_one, TauCeti.SU2.torusMatrix_apply_one_zero,
        TauCeti.pauli_apply, hexp]
  have haxis : axialSpinAxis n (g • axialStdPair n c) =
      (TauCeti.SU2.toSO3 g : M3) *ᵥ ![0, 0, 1] := by
    dsimp only [axialSpinAxis]
    have hsmul_mat : (((g • axialStdPair n c).μ z₀ : TauCeti.SU2) : M2) =
        (g : M2) * (axialSU2Lift (n : ℤ) z₀ : M2) * star (g : M2) := by
      rw [ContinuousHomogeneousSU2Pair.smul_μ, Submonoid.coe_mul, Submonoid.coe_mul,
        ← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star]
      rfl
    rw [hsmul_mat, htor, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
      show (-Complex.I) * Complex.I = (1 : ℂ) from by simp, one_smul,
      TauCeti.SU2.coe_toSO3, TauCeti.pauliRotation_mulVec, Submonoid.coe_inclusion]
  have hcol : (fun i : Fin 3 ↦ su2VecToSo3MatCLE (g • axialStdPair n c).Λ i 0) =
      (TauCeti.SU2.toSO3 g : M3) *ᵥ (c • ![0, 0, 1]) := by
    rw [ContinuousHomogeneousSU2Pair.su2VecToSo3MatCLE_smul_Λ]
    dsimp only [axialStdPair]
    rw [su2VecToSo3MatCLE.apply_symm_apply]
    ext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  dsimp only [axialSpinCoord]
  rw [haxis, hcol, TauCeti.SU2.coe_toSO3, TauCeti.dotProduct_pauliRotation_mulVec]
  simp [dotProduct, Fin.sum_univ_three]

/-- Every pair `p` with `axialDegreeNat p.μ = n ≥ 1` lies in the `SU(2)`-orbit of a unique
`axialStdPair n c`, namely `c = axialSpinCoord n p`. -/
theorem exists_smul_axialStdPair_of_pos {n : ℕ} (hn : 1 ≤ n)
    (p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom)
    (hdeg : axialDegreeNat p.μ = n) :
    ∃ g : TauCeti.SU2, g • axialStdPair n (axialSpinCoord n p) = p := by
  obtain ⟨u, hu⟩ := (axialDegreeNat_eq_iff p.μ n).mp hdeg
  have hu_μ : (u • p).μ = axialSU2Lift (n : ℤ) :=
    ContinuousMonoidHom.ext fun z ↦ hu z
  obtain ⟨c, hc⟩ := axialPair_col_zero_of_axialSU2Lift_pos hn (u • p) hu_μ
  have hup : u • p = axialStdPair n c :=
    ContinuousHomogeneousSU2Pair.ext hu_μ (su2VecToSo3MatCLE.injective
      (hc.trans (su2VecToSo3MatCLE.apply_symm_apply _).symm))
  have hp : u⁻¹ • axialStdPair n c = p := by
    rw [← hup, inv_smul_smul]
  have hcoord : axialSpinCoord n p = c := by
    rw [← hp, axialSpinCoord_smul_std hn]
  exact ⟨u⁻¹, hcoord ▸ hp⟩

/-- Euclidean norm of column `0` of `su2VecToSo3MatCLE p.Λ`, serving as the complete `SU(2)`-orbit
invariant on the `n = 0` (`p.μ = 1`) sector. -/
def axialZeroNorm
    (p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom) : {r : ℝ // 0 ≤ r} :=
  ⟨Real.sqrt ((fun i ↦ su2VecToSo3MatCLE p.Λ i 0) ⬝ᵥ (fun i ↦ su2VecToSo3MatCLE p.Λ i 0)),
    Real.sqrt_nonneg _⟩

theorem continuous_axialZeroNorm : Continuous axialZeroNorm := by
  have hcol : Continuous (fun p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom ↦
      (fun i : Fin 3 ↦ su2VecToSo3MatCLE p.Λ i 0)) :=
    continuous_pi fun i ↦ (continuous_apply 0).comp
      ((continuous_apply i).comp ContinuousHomogeneousSU2Pair.continuous_su2VecToSo3MatCLE_Λ)
  exact Continuous.subtype_mk (Real.continuous_sqrt.comp (hcol.dotProduct hcol)) _

theorem axialZeroNorm_smul (g : TauCeti.SU2)
    (p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom) :
    axialZeroNorm (g • p) = axialZeroNorm p := by
  apply Subtype.ext
  dsimp only [axialZeroNorm]
  congr 1
  have hcol : (fun i : Fin 3 ↦ su2VecToSo3MatCLE (g • p).Λ i 0) =
      (TauCeti.SU2.toSO3 g : M3) *ᵥ (fun i : Fin 3 ↦ su2VecToSo3MatCLE p.Λ i 0) := by
    rw [ContinuousHomogeneousSU2Pair.su2VecToSo3MatCLE_smul_Λ]
    ext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hcol, TauCeti.SU2.coe_toSO3, TauCeti.dotProduct_pauliRotation_mulVec]

theorem axialZeroNorm_std (r : {r : ℝ // 0 ≤ r}) :
    axialZeroNorm (axialStdPair 0 r.1) = r := by
  apply Subtype.ext
  dsimp only [axialZeroNorm, axialStdPair]
  rw [su2VecToSo3MatCLE.apply_symm_apply]
  simp [dotProduct, Fin.sum_univ_three, ← sq, Real.sqrt_sq r.2]

theorem exists_smul_axialStdPair_zero
    (p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom)
    (hdeg : axialDegreeNat p.μ = 0) :
    ∃ g : TauCeti.SU2, g • axialStdPair 0 (axialZeroNorm p).1 = p := by
  have hμ1 : p.μ = 1 := (axialDegreeNat_eq_zero_iff p.μ).mp hdeg
  let v : Fin 3 → ℝ := fun i ↦ su2VecToSo3MatCLE p.Λ i 0
  obtain ⟨O, hO⟩ := exists_so3_mulVec_eq_single_two_sqrt v
  obtain ⟨u, hu⟩ := TauCeti.SU2.toSO3_surjective O
  have hcols := axialPair_col_one_two_zero (u • p)
  have hM : su2VecToSo3MatCLE (u • p).Λ = !![0, 0, 0; 0, 0, 0; (axialZeroNorm p).1, 0, 0] := by
    have hc0 : (fun i ↦ su2VecToSo3MatCLE (u • p).Λ i 0) = ![0, 0, (axialZeroNorm p).1] := by
      have hmul : (fun i ↦ su2VecToSo3MatCLE (u • p).Λ i 0) = (O : M3) *ᵥ v := by
        rw [ContinuousHomogeneousSU2Pair.su2VecToSo3MatCLE_smul_Λ, hu]
        ext i; simp [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hmul, hO]; rfl
    ext i j
    have hi0 := congrFun hc0 i
    have hc1 := (hcols i).1
    have hc2 := (hcols i).2
    fin_cases i <;> fin_cases j <;> simp_all
  have hup : u • p = axialStdPair 0 (axialZeroNorm p).1 := by
    refine ContinuousHomogeneousSU2Pair.ext ?_ ?_
    · refine ContinuousMonoidHom.ext fun z ↦ ?_
      rw [ContinuousHomogeneousSU2Pair.smul_μ, hμ1, continuousMonoidHom_one_apply, mul_one,
        mul_inv_cancel, axialStdPair_μ, Nat.cast_zero, axialSU2Lift_zero,
        continuousMonoidHom_one_apply]
    · exact su2VecToSo3MatCLE.injective
        (hM.trans (su2VecToSo3MatCLE.apply_symm_apply _).symm)
  exact ⟨u⁻¹, by rw [← hup, inv_smul_smul]⟩

/-! ### 3. Global Homeomorphism of `ℳ^{ax}_±`, Connected Components, and Sharp Proposition 4.3 -/

private lemma axialDegreeNat_pair_smul (g : TauCeti.SU2)
    (p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom) :
    axialDegreeNat (g • p).μ = axialDegreeNat p.μ := by
  have h : (g • p).μ = g • p.μ := ContinuousMonoidHom.ext fun _ ↦ rfl
  rw [h, axialDegreeNat_smul]

private def axialPairToModel
    (p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom) :
    {r : ℝ // 0 ≤ r} ⊕ ({n : ℕ // 1 ≤ n} × ℝ) :=
  if h : axialDegreeNat p.μ = 0 then
    Sum.inl (axialZeroNorm p)
  else
    Sum.inr (⟨axialDegreeNat p.μ, Nat.one_le_iff_ne_zero.mpr h⟩,
      axialSpinCoord (axialDegreeNat p.μ) p)

private lemma axialPairToModel_smul (g : TauCeti.SU2)
    (p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom) :
    axialPairToModel (g • p) = axialPairToModel p := by
  have hdeg : axialDegreeNat (g • p).μ = axialDegreeNat p.μ := axialDegreeNat_pair_smul g p
  by_cases h0 : axialDegreeNat p.μ = 0
  · simp only [axialPairToModel, hdeg, h0, ↓reduceDIte]
    rw [axialZeroNorm_smul]
  · have h0' : ¬ axialDegreeNat (g • p).μ = 0 := hdeg ▸ h0
    simp only [axialPairToModel, h0', h0, ↓reduceDIte]
    let n := axialDegreeNat p.μ
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h0
    obtain ⟨u, hu⟩ := exists_smul_axialStdPair_of_pos hn p rfl
    have hgp : g • p = (g * u) • axialStdPair n (axialSpinCoord n p) :=
      (congrArg (g • ·) hu.symm).trans (mul_smul g u _).symm
    have hcoord : axialSpinCoord (axialDegreeNat (g • p).μ) (g • p) = axialSpinCoord n p := by
      rw [hdeg, hgp, axialSpinCoord_smul_std hn]
    exact congrArg Sum.inr (congrArg₂ Prod.mk (Subtype.ext hdeg) hcoord)

private lemma continuous_axialPairToModel : Continuous axialPairToModel := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hev : ∀ᶠ p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom in 𝓝 p₀,
      axialDegreeNat p.μ = axialDegreeNat p₀.μ :=
    (isLocallyConstant_axialDegreeNat.comp_continuous
      ContinuousHomogeneousSU2Pair.continuous_mu).eventually_eq p₀
  by_cases h0 : axialDegreeNat p₀.μ = 0
  · have hfun : axialPairToModel =ᶠ[𝓝 p₀] (fun p ↦ Sum.inl (axialZeroNorm p)) := by
      filter_upwards [hev] with p hp
      simp [axialPairToModel, hp.trans h0]
    have hc : Continuous (fun p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom ↦
        (Sum.inl (axialZeroNorm p) : {r : ℝ // 0 ≤ r} ⊕ ({n : ℕ // 1 ≤ n} × ℝ))) :=
      continuous_inl.comp continuous_axialZeroNorm
    exact hc.continuousAt.congr_of_eventuallyEq hfun
  · let n₀ : {n : ℕ // 1 ≤ n} := ⟨axialDegreeNat p₀.μ, Nat.one_le_iff_ne_zero.mpr h0⟩
    have hfun : axialPairToModel =ᶠ[𝓝 p₀]
        (fun p ↦ Sum.inr (n₀, axialSpinCoord n₀.1 p)) := by
      filter_upwards [hev] with p hp
      have hp_ne : ¬ axialDegreeNat p.μ = 0 := hp.symm ▸ h0
      simp only [axialPairToModel, hp_ne, ↓reduceDIte]
      exact congrArg Sum.inr (congrArg₂ Prod.mk (Subtype.ext hp) (by dsimp only [n₀]; rw [hp]))
    have hc : Continuous (fun p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom ↦
        (Sum.inr (n₀, axialSpinCoord n₀.1 p) : {r : ℝ // 0 ≤ r} ⊕ ({n : ℕ // 1 ≤ n} × ℝ))) :=
      continuous_inr.comp ((continuous_const (y := n₀)).prodMk (continuous_axialSpinCoord n₀.1))
    exact hc.continuousAt.congr_of_eventuallyEq hfun

private def axialModelToModuli :
    {r : ℝ // 0 ≤ r} ⊕ ({n : ℕ // 1 ≤ n} × ℝ) →
      ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom
  | Sum.inl r => ⟦axialStdPair 0 r.1⟧
  | Sum.inr (n, c) => ⟦axialStdPair n.1 c⟧

private lemma continuous_axialModelToModuli : Continuous axialModelToModuli := by
  refine continuous_sum_dom.mpr ⟨?_, ?_⟩
  · exact continuous_quotient_mk'.comp ((continuous_axialStdPair 0).comp continuous_subtype_val)
  · rw [continuous_iff_continuousAt]
    rintro ⟨n₀, c₀⟩
    have hopen : IsOpen ({n₀} ×ˢ (Set.univ : Set ℝ)) :=
      (isOpen_discrete {n₀}).prod isOpen_univ
    have hev : axialModelToModuli ∘ Sum.inr =ᶠ[𝓝 (n₀, c₀)]
        (fun q : {n : ℕ // 1 ≤ n} × ℝ ↦
          (⟦axialStdPair n₀.1 q.2⟧ :
            ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom)) := by
      filter_upwards [hopen.mem_nhds ⟨rfl, trivial⟩] with ⟨n, c⟩ ⟨hn, _⟩
      have hne : n = n₀ := hn
      subst hne; rfl
    have hcont_std : Continuous (fun q : {n : ℕ // 1 ≤ n} × ℝ ↦
        (⟦axialStdPair n₀.1 q.2⟧ :
          ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom)) :=
      continuous_quotient_mk'.comp ((continuous_axialStdPair n₀.1).comp continuous_snd)
    exact hcont_std.continuousAt.congr_of_eventuallyEq hev

/-- **Global classification of the axial `SU(2)` moduli space**: `ℳ^{ax}_+` is homeomorphic to
`ℝ_{≥ 0} ⊕ (ℕ_{≥ 1} × ℝ)` (a single half-line component at spin degree `n = 0`, together with a
countably infinite family of real-line components indexed by `n ≥ 1`). -/
def axialContinuousSU2ModuliHomeomorph :
    ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom ≃ₜ
      {r : ℝ // 0 ≤ r} ⊕ ({n : ℕ // 1 ≤ n} × ℝ) where
  toFun := Quotient.lift axialPairToModel fun _ _ ⟨g, hg⟩ ↦ hg ▸ axialPairToModel_smul g _
  invFun := axialModelToModuli
  left_inv q := Quotient.inductionOn' q fun p ↦ by
    change axialModelToModuli (axialPairToModel p) = ⟦p⟧
    by_cases h0 : axialDegreeNat p.μ = 0
    · simp only [axialPairToModel, h0, ↓reduceDIte, axialModelToModuli]
      obtain ⟨g, hg⟩ := exists_smul_axialStdPair_zero p h0
      have hs : (⟦g • axialStdPair 0 (axialZeroNorm p).1⟧ :
          ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom) =
        ⟦axialStdPair 0 (axialZeroNorm p).1⟧ := Quotient.sound ⟨g, rfl⟩
      exact hs.symm.trans (congrArg Quotient.mk'' hg)
    · simp only [axialPairToModel, h0, ↓reduceDIte, axialModelToModuli]
      obtain ⟨g, hg⟩ := exists_smul_axialStdPair_of_pos (Nat.one_le_iff_ne_zero.mpr h0) p rfl
      have hs : (⟦g • axialStdPair (axialDegreeNat p.μ) (axialSpinCoord (axialDegreeNat p.μ) p)⟧ :
          ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom) =
        ⟦axialStdPair (axialDegreeNat p.μ) (axialSpinCoord (axialDegreeNat p.μ) p)⟧ :=
        Quotient.sound ⟨g, rfl⟩
      exact hs.symm.trans (congrArg Quotient.mk'' hg)
  right_inv x := by
    rcases x with r | ⟨n, c⟩
    · dsimp only [axialModelToModuli]
      change axialPairToModel (axialStdPair 0 r.1) = Sum.inl r
      simp [axialPairToModel, axialZeroNorm_std]
    · dsimp only [axialModelToModuli]
      change axialPairToModel (axialStdPair n.1 c) = Sum.inr (n, c)
      have hn0 : axialDegreeNat (axialStdPair n.1 c).μ = n.1 :=
        axialDegreeNat_axialSU2Lift_nat n.1
      have hne : ¬ axialDegreeNat (axialStdPair n.1 c).μ = 0 := by omega
      simp only [axialPairToModel, hne, ↓reduceDIte]
      have hc : axialSpinCoord (axialDegreeNat (axialStdPair n.1 c).μ)
          (axialStdPair n.1 c) = c := by
        rw [hn0]
        simpa only [one_smul] using axialSpinCoord_smul_std n.2 1 c
      exact congrArg Sum.inr (congrArg₂ Prod.mk (Subtype.ext hn0) hc)
  continuous_toFun :=
    continuous_quotient_lift_continuousHomogeneousSU2Moduli axialPairToModel
      axialPairToModel_smul continuous_axialPairToModel
  continuous_invFun := continuous_axialModelToModuli

/-- Homeomorphism `ℳ^{ax}_- ≃ₜ ℳ^{ax}_+` induced by Circle inversion `z ↦ z⁻¹` (`paper.tex`,
line 469). -/
def axialPosNegSU2ModuliHomeomorph :
    ContinuousHomogeneousSU2Moduli Circle axialIsoNeg.toMonoidHom ≃ₜ
      ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom :=
  let pairInv : ContinuousHomogeneousSU2Pair Circle axialIsoNeg.toMonoidHom →
      ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom := fun p ↦
    { μ := p.μ.comp (Circle.zpowContinuousMonoidHom (-1))
      Λ := p.Λ
      equivariant := fun z v ↦ by
        have h := p.equivariant z⁻¹ v
        simpa [axialIsoNeg_apply] using h }
  let pairInvBack : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom →
      ContinuousHomogeneousSU2Pair Circle axialIsoNeg.toMonoidHom := fun p ↦
    { μ := p.μ.comp (Circle.zpowContinuousMonoidHom (-1))
      Λ := p.Λ
      equivariant := fun z v ↦ by
        have h := p.equivariant z⁻¹ v
        simpa [axialIsoNeg_apply] using h }
  have hcont1 : Continuous pairInv := by
    rw [ContinuousHomogeneousSU2Pair.isInducing_toProd.continuous_iff]
    refine ((((Circle.zpowContinuousMonoidHom (-1)).continuous_comp_left).comp
      ContinuousHomogeneousSU2Pair.continuous_mu).prodMk
      ContinuousHomogeneousSU2Pair.continuous_su2VecToSo3MatCLE_Λ).congr fun p ↦ ?_
    simp [pairInv]
  have hcont2 : Continuous pairInvBack := by
    rw [ContinuousHomogeneousSU2Pair.isInducing_toProd.continuous_iff]
    refine ((((Circle.zpowContinuousMonoidHom (-1)).continuous_comp_left).comp
      ContinuousHomogeneousSU2Pair.continuous_mu).prodMk
      ContinuousHomogeneousSU2Pair.continuous_su2VecToSo3MatCLE_Λ).congr fun p ↦ ?_
    simp [pairInvBack]
  { toFun := Quotient.lift (fun p ↦ ⟦pairInv p⟧) fun p₁ p₂ ⟨g, hg⟩ ↦ by
      apply Quotient.sound
      refine ⟨g, ContinuousHomogeneousSU2Pair.ext ?_ ?_⟩
      · refine ContinuousMonoidHom.ext fun z ↦ ?_
        rw [ContinuousHomogeneousSU2Pair.smul_μ]
        change g * p₂.μ (Circle.zpowContinuousMonoidHom (-1) z) * g⁻¹ =
          p₁.μ (Circle.zpowContinuousMonoidHom (-1) z)
        exact congrArg (fun q ↦ q.μ (Circle.zpowContinuousMonoidHom (-1) z)) hg
      · exact congrArg (fun q ↦ q.Λ) hg
    invFun := Quotient.lift (fun p ↦ ⟦pairInvBack p⟧) fun p₁ p₂ ⟨g, hg⟩ ↦ by
      apply Quotient.sound
      refine ⟨g, ContinuousHomogeneousSU2Pair.ext ?_ ?_⟩
      · refine ContinuousMonoidHom.ext fun z ↦ ?_
        rw [ContinuousHomogeneousSU2Pair.smul_μ]
        change g * p₂.μ (Circle.zpowContinuousMonoidHom (-1) z) * g⁻¹ =
          p₁.μ (Circle.zpowContinuousMonoidHom (-1) z)
        exact congrArg (fun q ↦ q.μ (Circle.zpowContinuousMonoidHom (-1) z)) hg
      · exact congrArg (fun q ↦ q.Λ) hg
    left_inv := fun q ↦ Quotient.inductionOn' q fun p ↦ congrArg Quotient.mk'' <| by
      refine ContinuousHomogeneousSU2Pair.ext (ContinuousMonoidHom.ext fun z ↦ ?_) rfl
      change p.μ (Circle.zpowContinuousMonoidHom (-1)
        (Circle.zpowContinuousMonoidHom (-1) z)) = p.μ z
      rw [Circle.zpowContinuousMonoidHom_apply, Circle.zpowContinuousMonoidHom_apply,
        _root_.zpow_neg_one, _root_.zpow_neg_one, inv_inv]
    right_inv := fun q ↦ Quotient.inductionOn' q fun p ↦ congrArg Quotient.mk'' <| by
      refine ContinuousHomogeneousSU2Pair.ext (ContinuousMonoidHom.ext fun z ↦ ?_) rfl
      change p.μ (Circle.zpowContinuousMonoidHom (-1)
        (Circle.zpowContinuousMonoidHom (-1) z)) = p.μ z
      rw [Circle.zpowContinuousMonoidHom_apply, Circle.zpowContinuousMonoidHom_apply,
        _root_.zpow_neg_one, _root_.zpow_neg_one, inv_inv]
    continuous_toFun := Continuous.quotient_lift (continuous_quotient_mk'.comp hcont1) _
    continuous_invFun := Continuous.quotient_lift (continuous_quotient_mk'.comp hcont2) _ }

/-- Spin degree descending to the axial moduli space `ℳ^{ax}_+`. -/
def axialModuliDegree :
    ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom → ℕ :=
  Quotient.lift (fun p ↦ axialDegreeNat p.μ) fun _ _ ⟨g, hg⟩ ↦ hg ▸ axialDegreeNat_pair_smul g _

theorem axialModuliDegree_mk (p : ContinuousHomogeneousSU2Pair Circle axialIsoPos.toMonoidHom) :
    axialModuliDegree ⟦p⟧ = axialDegreeNat p.μ :=
  (rfl)

theorem axialModuliDegree_std (n : ℕ) (c : ℝ) :
    axialModuliDegree ⟦axialStdPair n c⟧ = n :=
  axialDegreeNat_axialSU2Lift_nat n

theorem continuous_axialModuliDegree : Continuous axialModuliDegree :=
  continuous_quotient_lift_continuousHomogeneousSU2Moduli (fun p ↦ axialDegreeNat p.μ)
    axialDegreeNat_pair_smul
    (continuous_axialDegreeNat.comp ContinuousHomogeneousSU2Pair.continuous_mu)

/-- Explicit non-vacuity witness for every positive spin sector `n ≥ 1`. -/
theorem axialModuliDegree_std_pos (n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    1 ≤ axialModuliDegree ⟦axialStdPair n c⟧ := by
  rw [axialModuliDegree_std]; exact hn

private def modelSectorSet : ℕ → Set ({r : ℝ // 0 ≤ r} ⊕ ({n : ℕ // 1 ≤ n} × ℝ))
  | 0 => Set.range Sum.inl
  | n + 1 => Sum.inr '' ({⟨n + 1, Nat.succ_pos n⟩} ×ˢ Set.univ)

/-- Countable connected components of `ℳ^{ax}_+`, canonically indexed by `ℕ`. -/
def axialSU2ModuliConnectedComponentsEquivNat :
    ConnectedComponents (ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom) ≃ ℕ := by
  let U : ℕ → Set (ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom) :=
    fun k ↦ axialModuliDegree ⁻¹' {k}
  have hU_eq (k : ℕ) : U k = axialContinuousSU2ModuliHomeomorph ⁻¹' (modelSectorSet k) := by
    ext q
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    change axialDegreeNat p.μ = k ↔ axialPairToModel p ∈ modelSectorSet k
    dsimp only [axialPairToModel]
    cases k with
    | zero =>
      by_cases h0 : axialDegreeNat p.μ = 0 <;> simp [h0, modelSectorSet]
    | succ n =>
      by_cases h0 : axialDegreeNat p.μ = 0
      · simp [h0, modelSectorSet]
      · simp [h0, modelSectorSet, Subtype.ext_iff]
  have hclopen (k : ℕ) : IsClopen (U k) :=
    (isClopen_discrete {k}).preimage continuous_axialModuliDegree
  have hdisj : Pairwise (Function.onFun Disjoint U) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ hxi hxj ↦ hij (hxi.symm.trans hxj)
  have hunion : ⋃ k, U k = Set.univ := Set.eq_univ_iff_forall.mpr fun q ↦
    Set.mem_iUnion.mpr ⟨axialModuliDegree q, rfl⟩
  have hconn (k : ℕ) : IsConnected (U k) := by
    rw [hU_eq k]
    have himg : axialContinuousSU2ModuliHomeomorph.symm '' (modelSectorSet k) =
        axialContinuousSU2ModuliHomeomorph ⁻¹' (modelSectorSet k) := by
      ext q; constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hq; exact ⟨_, hq, axialContinuousSU2ModuliHomeomorph.symm_apply_apply q⟩
    cases k with
    | zero =>
      let g : ℝ → ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom :=
        fun r ↦ axialContinuousSU2ModuliHomeomorph.symm (Sum.inl ⟨max r 0, le_max_right r 0⟩)
      have hg : Continuous g :=
        axialContinuousSU2ModuliHomeomorph.symm.continuous.comp
          (continuous_inl.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _))
      have hrange : g '' Set.univ = axialContinuousSU2ModuliHomeomorph ⁻¹' (modelSectorSet 0) := by
        rw [← himg]
        ext q; constructor
        · rintro ⟨r, _, rfl⟩; exact ⟨Sum.inl ⟨max r 0, le_max_right r 0⟩, ⟨_, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
          refine ⟨r.1, trivial, ?_⟩
          dsimp only [g]
          congr 2
          exact Subtype.ext (max_eq_left r.2)
      rw [← hrange]
      exact isConnected_univ.image g hg.continuousOn
    | succ n =>
      let g : ℝ → ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom :=
        fun c ↦ axialContinuousSU2ModuliHomeomorph.symm
          (Sum.inr (⟨n + 1, Nat.succ_pos n⟩, c))
      have hg : Continuous g :=
        axialContinuousSU2ModuliHomeomorph.symm.continuous.comp
          (continuous_inr.comp (continuous_const.prodMk continuous_id))
      have hrange : g '' Set.univ =
          axialContinuousSU2ModuliHomeomorph ⁻¹' (modelSectorSet (n + 1)) := by
        rw [← himg]
        ext q; simp [g, modelSectorSet]
      rw [← hrange]
      exact isConnected_univ.image g hg.continuousOn
  exact ConnectedComponents.equivOfIsClopenOfIsConnected hclopen hdisj hunion hconn

/-- The closed half-line `ℝ_{≥ 0}` is not homeomorphic to `ℝ` (`ℝ_{≥ 0} \ {0}` is connected,
whereas removing any point disconnects `ℝ`). -/
theorem not_nonempty_nonneg_homeomorph_real : ¬ Nonempty ({r : ℝ // 0 ≤ r} ≃ₜ ℝ) := by
  rintro ⟨h⟩
  let z₀ : {r : ℝ // 0 ≤ r} := ⟨0, le_refl 0⟩
  let x₀ : ℝ := h z₀
  let S : Set {r : ℝ // 0 ≤ r} := {z₀}ᶜ
  have hS_conn : IsPreconnected S := by
    let g : ℝ → {r : ℝ // 0 ≤ r} := fun t ↦ ⟨max t 0, le_max_right t 0⟩
    have hg : Continuous g := Continuous.subtype_mk (continuous_id.max continuous_const) _
    have himg : g '' Set.Ioi 0 = S := by
      ext r; constructor
      · rintro ⟨t, ht : 0 < t, rfl⟩
        change g t ≠ z₀
        intro heq
        have hval : max t 0 = 0 := congrArg Subtype.val heq
        rw [max_eq_left (le_of_lt ht)] at hval
        linarith
      · intro hr
        have hpos : 0 < r.1 := lt_of_le_of_ne r.2 fun h0 ↦ hr (Subtype.ext h0.symm)
        refine ⟨r.1, hpos, Subtype.ext ?_⟩
        dsimp only [g]
        exact max_eq_left r.2
    rw [← himg]
    exact isPreconnected_Ioi.image g hg.continuousOn
  have himg_conn : IsPreconnected (h '' S) := hS_conn.image h h.continuous.continuousOn
  have himg_eq : h '' S = {x : ℝ | x ≠ x₀} := by
    ext x; constructor
    · rintro ⟨r, hr, rfl⟩
      exact fun heq ↦ hr (h.injective heq)
    · intro hx
      refine ⟨h.symm x, fun hz ↦ hx ?_, h.apply_symm_apply x⟩
      change x = h z₀
      rw [← hz, h.apply_symm_apply]
  rw [himg_eq] at himg_conn
  have hcov : {x : ℝ | x ≠ x₀} ⊆ Set.Iio x₀ ∪ Set.Ioi x₀ := fun x hx ↦ lt_or_gt_of_ne hx
  have h1 : ({x : ℝ | x ≠ x₀} ∩ Set.Iio x₀).Nonempty :=
    ⟨x₀ - 1, ne_of_lt (by linarith), show x₀ - 1 < x₀ by linarith⟩
  have h2 : ({x : ℝ | x ≠ x₀} ∩ Set.Ioi x₀).Nonempty :=
    ⟨x₀ + 1, ne_of_gt (by linarith), show x₀ < x₀ + 1 by linarith⟩
  obtain ⟨y, _, hy1, hy2⟩ := himg_conn (Set.Iio x₀) (Set.Ioi x₀) isOpen_Iio isOpen_Ioi hcov h1 h2
  exact lt_asymm hy1 hy2

private lemma connectedComponent_eq_degree_fiber
    (q : ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom) :
    connectedComponent q = axialModuliDegree ⁻¹' {axialModuliDegree q} := by
  let U : Set (ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom) :=
    axialModuliDegree ⁻¹' {axialModuliDegree q}
  have hclopen : IsClopen U := (isClopen_discrete _).preimage continuous_axialModuliDegree
  apply Subset.antisymm (hclopen.connectedComponent_subset rfl)
  obtain ⟨p₀, rfl⟩ := Quotient.exists_rep q
  by_cases h0 : axialDegreeNat p₀.μ = 0
  · let g : {r : ℝ // 0 ≤ r} → ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom :=
      fun r ↦ axialContinuousSU2ModuliHomeomorph.symm (Sum.inl r)
    have hg : Continuous g :=
      axialContinuousSU2ModuliHomeomorph.symm.continuous.comp continuous_inl
    have hconn : IsPreconnected (Set.range g) := by
      rw [← Set.image_univ]
      exact (@isPreconnected_univ {r : ℝ // 0 ≤ r} _
        (Subtype.connectedSpace isConnected_Ici).toPreconnectedSpace).image g hg.continuousOn
    have hp₀_mem : (⟦p₀⟧ : ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom) ∈
        Set.range g := by
      refine ⟨axialZeroNorm p₀, ?_⟩
      dsimp only [g]
      have hmk : axialContinuousSU2ModuliHomeomorph ⟦p₀⟧ = Sum.inl (axialZeroNorm p₀) := by
        change axialPairToModel p₀ = _
        simp [axialPairToModel, h0]
      rw [← hmk, Homeomorph.symm_apply_apply]
    have hU_sub : U ⊆ Set.range g := by
      intro x hx
      obtain ⟨p, rfl⟩ := Quotient.exists_rep x
      have hp0 : axialDegreeNat p.μ = 0 := hx.trans h0
      refine ⟨axialZeroNorm p, ?_⟩
      dsimp only [g]
      have hmk : axialContinuousSU2ModuliHomeomorph ⟦p⟧ = Sum.inl (axialZeroNorm p) := by
        change axialPairToModel p = _
        simp [axialPairToModel, hp0]
      rw [← hmk, Homeomorph.symm_apply_apply]
    exact hU_sub.trans (hconn.subset_connectedComponent hp₀_mem)
  · let n₀ : {n : ℕ // 1 ≤ n} := ⟨axialDegreeNat p₀.μ, Nat.one_le_iff_ne_zero.mpr h0⟩
    let g : ℝ → ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom :=
      fun c ↦ axialContinuousSU2ModuliHomeomorph.symm (Sum.inr (n₀, c))
    have hg : Continuous g :=
      axialContinuousSU2ModuliHomeomorph.symm.continuous.comp
        (continuous_inr.comp (continuous_const.prodMk continuous_id))
    have hconn : IsPreconnected (Set.range g) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image g hg.continuousOn
    have hp₀_mem : (⟦p₀⟧ : ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom) ∈
        Set.range g := by
      refine ⟨axialSpinCoord n₀.1 p₀, ?_⟩
      dsimp only [g]
      have hmk : axialContinuousSU2ModuliHomeomorph ⟦p₀⟧ =
          Sum.inr (n₀, axialSpinCoord n₀.1 p₀) := by
        change axialPairToModel p₀ = _
        simp [axialPairToModel, h0, n₀]
      rw [← hmk, Homeomorph.symm_apply_apply]
    have hU_sub : U ⊆ Set.range g := by
      intro x hx
      obtain ⟨p, rfl⟩ := Quotient.exists_rep x
      have hp_eq : axialDegreeNat p.μ = axialDegreeNat p₀.μ := hx
      refine ⟨axialSpinCoord n₀.1 p, ?_⟩
      dsimp only [g]
      have hmk : axialContinuousSU2ModuliHomeomorph ⟦p⟧ =
          Sum.inr (n₀, axialSpinCoord n₀.1 p) := by
        change axialPairToModel p = _
        have hp_ne : ¬ axialDegreeNat p.μ = 0 := hp_eq.symm ▸ h0
        simp only [axialPairToModel, hp_ne, ↓reduceDIte]
        exact congrArg Sum.inr
          (congrArg₂ Prod.mk (Subtype.ext hp_eq) (by dsimp only [n₀]; rw [hp_eq]))
      rw [← hmk, Homeomorph.symm_apply_apply]
    exact hU_sub.trans (hconn.subset_connectedComponent hp₀_mem)

private def modelProjZero :
    {r : ℝ // 0 ≤ r} ⊕ ({n : ℕ // 1 ≤ n} × ℝ) → {r : ℝ // 0 ≤ r}
  | Sum.inl r => r
  | Sum.inr _ => ⟨0, le_refl 0⟩

private lemma continuous_modelProjZero : Continuous modelProjZero :=
  continuous_sum_dom.mpr ⟨continuous_id, continuous_const⟩

private def modelProjCoord :
    {r : ℝ // 0 ≤ r} ⊕ ({n : ℕ // 1 ≤ n} × ℝ) → ℝ
  | Sum.inl _ => 0
  | Sum.inr (_, c) => c

private lemma continuous_modelProjCoord : Continuous modelProjCoord :=
  continuous_sum_dom.mpr ⟨continuous_const, continuous_snd⟩

private def modelProjPos :
    {r : ℝ // 0 ≤ r} ⊕ ({n : ℕ // 1 ≤ n} × ℝ) → ({n : ℕ // 1 ≤ n} × ℝ)
  | Sum.inl _ => (⟨1, le_refl 1⟩, 0)
  | Sum.inr nc => nc

private lemma continuous_modelProjPos : Continuous modelProjPos :=
  continuous_sum_dom.mpr ⟨continuous_const, continuous_id⟩

/-- The `n = 0` connected component of `ℳ^{ax}_+` (trivial spin lift `μ = 1`) is homeomorphic to
the closed half-line `ℝ_{≥ 0}`. -/
def connectedComponentZeroHomeomorphNonneg :
    connectedComponent
        (⟦axialStdPair 0 0⟧ : ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom) ≃ₜ
      {r : ℝ // 0 ≤ r} where
  toFun x := modelProjZero (axialContinuousSU2ModuliHomeomorph x.1)
  invFun r :=
    ⟨axialContinuousSU2ModuliHomeomorph.symm (Sum.inl r), by
      rw [connectedComponent_eq_degree_fiber, axialModuliDegree_std]
      change axialModuliDegree ⟦axialStdPair 0 r.1⟧ = 0
      exact axialModuliDegree_std 0 r.1⟩
  left_inv x := Subtype.ext <| by
    have hm : x.1 ∈ axialModuliDegree ⁻¹' {axialModuliDegree ⟦axialStdPair 0 0⟧} :=
      Eq.subset (connectedComponent_eq_degree_fiber _) x.2
    have hx : axialModuliDegree x.1 = 0 := hm.trans (axialModuliDegree_std 0 0)
    obtain ⟨p, hp⟩ := Quotient.exists_rep x.1
    have hp0 : axialDegreeNat p.μ = 0 := by rw [← hp] at hx; exact hx
    have hmod : axialContinuousSU2ModuliHomeomorph x.1 = Sum.inl (axialZeroNorm p) := by
      rw [← hp]; change axialPairToModel p = _; simp [axialPairToModel, hp0]
    change axialContinuousSU2ModuliHomeomorph.symm
        (Sum.inl (modelProjZero (axialContinuousSU2ModuliHomeomorph x.1))) = x.1
    rw [hmod]
    dsimp only [modelProjZero]
    rw [← hmod, Homeomorph.symm_apply_apply]
  right_inv r := by
    change modelProjZero (axialContinuousSU2ModuliHomeomorph
      (axialContinuousSU2ModuliHomeomorph.symm (Sum.inl r))) = r
    rw [Homeomorph.apply_symm_apply]
    rfl
  continuous_toFun :=
    continuous_modelProjZero.comp
      (axialContinuousSU2ModuliHomeomorph.continuous.comp continuous_subtype_val)
  continuous_invFun :=
    Continuous.subtype_mk
      (axialContinuousSU2ModuliHomeomorph.symm.continuous.comp continuous_inl) fun r ↦ by
        rw [connectedComponent_eq_degree_fiber, axialModuliDegree_std]
        change axialModuliDegree ⟦axialStdPair 0 r.1⟧ = 0
        exact axialModuliDegree_std 0 r.1

/-- **Counterexample to literal Proposition 4.3 (`paper.tex`, line 436)**: not every connected
component of `ℳ^{ax}_+` is homeomorphic to `ℝ` (the `n = 0` component is `ℝ_{≥ 0} ≄ₜ ℝ`). -/
theorem not_forall_connectedComponent_axialSU2Moduli_homeomorph_real :
    ¬ ∀ q : ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom,
      Nonempty (connectedComponent q ≃ₜ ℝ) := by
  intro hall
  obtain ⟨h⟩ := hall ⟦axialStdPair 0 0⟧
  exact not_nonempty_nonneg_homeomorph_real ⟨connectedComponentZeroHomeomorphNonneg.symm.trans h⟩

/-- Explicit homeomorphism `connectedComponent q ≃ₜ ℝ` for any point `q ∈ ℳ^{ax}_+` with nontrivial
spin lift (`1 ≤ axialModuliDegree q`). -/
def connectedComponentHomeomorphRealOfPos
    {q : ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom}
    (hq : 1 ≤ axialModuliDegree q) :
    connectedComponent q ≃ₜ ℝ where
  toFun x := modelProjCoord (axialContinuousSU2ModuliHomeomorph x.1)
  invFun c :=
    ⟨axialContinuousSU2ModuliHomeomorph.symm (Sum.inr (⟨axialModuliDegree q, hq⟩, c)), by
      rw [connectedComponent_eq_degree_fiber]
      change axialModuliDegree ⟦axialStdPair (axialModuliDegree q) c⟧ = axialModuliDegree q
      exact axialModuliDegree_std _ c⟩
  left_inv x := Subtype.ext <| by
    have hx : axialModuliDegree x.1 = axialModuliDegree q :=
      Eq.subset (connectedComponent_eq_degree_fiber q) x.2
    obtain ⟨p, hp⟩ := Quotient.exists_rep x.1
    have hp_deg : axialDegreeNat p.μ = axialModuliDegree q := by rw [← hp] at hx; exact hx
    have hp_ne : ¬ axialDegreeNat p.μ = 0 := by omega
    have hmod : axialContinuousSU2ModuliHomeomorph x.1 =
        Sum.inr (⟨axialModuliDegree q, hq⟩, axialSpinCoord (axialDegreeNat p.μ) p) := by
      rw [← hp]; change axialPairToModel p = _
      simp only [axialPairToModel, hp_ne, ↓reduceDIte]
      exact congrArg Sum.inr (congrArg₂ Prod.mk (Subtype.ext hp_deg) rfl)
    change axialContinuousSU2ModuliHomeomorph.symm (Sum.inr (⟨axialModuliDegree q, hq⟩,
        modelProjCoord (axialContinuousSU2ModuliHomeomorph x.1))) = x.1
    rw [hmod]
    dsimp only [modelProjCoord]
    rw [← hmod, Homeomorph.symm_apply_apply]
  right_inv c := by
    change modelProjCoord (axialContinuousSU2ModuliHomeomorph
      (axialContinuousSU2ModuliHomeomorph.symm (Sum.inr (⟨axialModuliDegree q, hq⟩, c)))) = c
    rw [Homeomorph.apply_symm_apply]
    rfl
  continuous_toFun :=
    continuous_modelProjCoord.comp
      (axialContinuousSU2ModuliHomeomorph.continuous.comp continuous_subtype_val)
  continuous_invFun :=
    Continuous.subtype_mk (axialContinuousSU2ModuliHomeomorph.symm.continuous.comp
      (continuous_inr.comp (continuous_const.prodMk continuous_id))) fun c ↦ by
        rw [connectedComponent_eq_degree_fiber]
        change axialModuliDegree ⟦axialStdPair (axialModuliDegree q) c⟧ = axialModuliDegree q
        exact axialModuliDegree_std _ c

/-- **Proposition 4.3 (sharp repaired form)**: every connected component of `ℳ^{ax}_+` with
nontrivial spin lift (`1 ≤ axialModuliDegree q`) is homeomorphic to `ℝ`. -/
theorem connectedComponent_axialSU2Moduli_homeomorph_real_of_pos
    {q : ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom}
    (hq : 1 ≤ axialModuliDegree q) :
    Nonempty (connectedComponent q ≃ₜ ℝ) :=
  ⟨connectedComponentHomeomorphRealOfPos hq⟩

/-- Open/clopen nontrivial-spin locus `{q ∈ ℳ^{ax}_+ | 1 ≤ axialModuliDegree q}` homeomorphic to
`ℕ_{≥ 1} × ℝ`. -/
def axialPosSectorHomeomorph :
    {q : ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom //
      1 ≤ axialModuliDegree q} ≃ₜ ({n : ℕ // 1 ≤ n} × ℝ) where
  toFun x := modelProjPos (axialContinuousSU2ModuliHomeomorph x.1)
  invFun nc :=
    ⟨axialContinuousSU2ModuliHomeomorph.symm (Sum.inr nc), by
      change 1 ≤ axialModuliDegree ⟦axialStdPair nc.1.1 nc.2⟧
      rw [axialModuliDegree_std]
      exact nc.1.2⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨p, hp⟩ := Quotient.exists_rep x.1
    have hp_pos : 1 ≤ axialDegreeNat p.μ := by
      have hx := x.2; rw [← hp] at hx; exact hx
    have hp_ne : ¬ axialDegreeNat p.μ = 0 := by omega
    have hmod : axialContinuousSU2ModuliHomeomorph x.1 =
        Sum.inr (⟨axialDegreeNat p.μ, hp_pos⟩, axialSpinCoord (axialDegreeNat p.μ) p) := by
      rw [← hp]; change axialPairToModel p = _
      simp [axialPairToModel, hp_ne]
    change axialContinuousSU2ModuliHomeomorph.symm
        (Sum.inr (modelProjPos (axialContinuousSU2ModuliHomeomorph x.1))) = x.1
    rw [hmod]
    dsimp only [modelProjPos]
    rw [← hmod, Homeomorph.symm_apply_apply]
  right_inv nc := by
    change modelProjPos (axialContinuousSU2ModuliHomeomorph
      (axialContinuousSU2ModuliHomeomorph.symm (Sum.inr nc))) = nc
    rw [Homeomorph.apply_symm_apply]
    rfl
  continuous_toFun :=
    continuous_modelProjPos.comp
      (axialContinuousSU2ModuliHomeomorph.continuous.comp continuous_subtype_val)
  continuous_invFun :=
    Continuous.subtype_mk
      (axialContinuousSU2ModuliHomeomorph.symm.continuous.comp continuous_inr) fun nc ↦ by
        change 1 ≤ axialModuliDegree ⟦axialStdPair nc.1.1 nc.2⟧
        rw [axialModuliDegree_std]
        exact nc.1.2

/-- **Comparison of axial moduli spaces (`paper.tex`, line 473)**: the connected metric-compatible
moduli space `𝒜^{ax} / 𝒢^{ax}` (`≃ₜ ℝ × ℝ_{≥ 0}`) is not homeomorphic to `ℳ^{ax}_+` (which has
countably infinitely many connected components). -/
theorem not_nonempty_axialModuli_homeomorph_su2Moduli :
    ¬ Nonempty (AxialModuliQuotient ≃ₜ
      ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom) := by
  rintro ⟨h⟩
  have : ContractibleSpace AxialModuliQuotient := contractibleSpace_axialModuli
  have : ConnectedSpace
      (ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom) :=
    (Homeomorph.connectedSpace_iff h).mp inferInstance
  have hsub : Subsingleton
      (ConnectedComponents (ContinuousHomogeneousSU2Moduli Circle axialIsoPos.toMonoidHom)) :=
    inferInstance
  exact Nat.zero_ne_one
    (axialSU2ModuliConnectedComponentsEquivNat.symm.injective (hsub.elim _ _))

end Papers.arxiv_2507_06104
