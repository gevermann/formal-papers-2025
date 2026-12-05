module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Gioia, Anton A. Burkov, Taylor L.
   Hughes, "No-go theorem for single time-reversal invariant symmetry-protected Dirac fermions
   in 3+1d", arXiv:2508.19329 (v1), https://arxiv.org/abs/2508.19329. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19329.AnomalyForms
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases

/-!
# Anomaly Non-Vanishing Witnesses and Multi-Node UV Pullback Identities

Concrete differential-form evaluation witnesses on `ℝ⁴` and `ℝ⁵` together with the general
two-charge `(q_R, q_L)` UV anomaly pullback (`eq:OmegaUV`) of `arXiv:2508.19329v1` under standard
Lean axioms:

1. **Dimension-independent wedge evaluation & `ℝ⁴`/`ℝ⁵` non-vanishing**: sharp equivalences
   characterizing the vanishing of `weylCSForm`, `weylBoundaryForm`, `internalUVAnomalyForm`,
   `crystalUVAnomalyForm`, and scaled `vortexPumpBoundaryForm`.
2. **General `(q_R, q_L)` UV pullback (`eq:OmegaUV`, `arxiv.tex:1101–1106`)**: exact pullback of
   `diracCSForm` under `A_R = A + q_R z̃`, `A_L = A + q_L z̃`, full cancellation for opposite-charge
   Dirac pairs (`sec:spinel`, `arxiv.tex:1206–1210`), layering/cubic/gravitational cancellation for
   TR-invariant 4-node Weyl semimetals (`sec:TinvariantWeyl`, `arxiv.tex:1283`), and unquantized
   magnetic WSM Hall conductivity (`sec:TbrokenWeyl`, `arxiv.tex:1107–1116`).
-/

public section

namespace Papers.arxiv_2508_19329

open TauCeti
open scoped Manifold ContDiff

/-! ## 1. Dimension-Independent Exterior Evaluation and `ℝ⁴`/`ℝ⁵` Anomaly Non-Vanishing -/

section ConcreteFormWitnesses

private theorem perm_decompose_zero_sign {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (0, τ)) = Equiv.Perm.sign τ := by
  classical
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    rw [Equiv.Perm.decomposeFin_symm_of_one, Equiv.swap_self, map_one]
    exact map_one Equiv.Perm.sign
  | swap_mul σ x y hxy ih =>
    have hmul : Equiv.Perm.decomposeFin.symm (0, Equiv.swap x y * σ) =
        Equiv.swap x.succ y.succ * Equiv.Perm.decomposeFin.symm (0, σ) := by
      ext i
      cases i using Fin.cases with
      | zero =>
        simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.coe_mul, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm]
      | succ j =>
        simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
          Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases hjx : σ j = x
        · rw [hjx, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases hjy : σ j = y
          · rw [hjy, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hjx hjy,
              Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hjx)
                (Fin.succ_injective _ |>.ne hjy)]
    rw [hmul, map_mul, map_mul, Equiv.Perm.sign_swap (Fin.succ_injective _ |>.ne hxy),
      Equiv.Perm.sign_swap hxy, ih]

/-- If a `1`-form `α` satisfies `α(v₀) = 1` and `α(v_{j+1}) = 0` for all `j : Fin k`, then
`(α ∧ om)(v₀, v₁, ..., v_k) = om(v₁, ..., v_k)` for every `k`-form `om`. -/
private theorem wedge_one_eval_eq_of_ortho {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (k : ℕ) (α : SmoothForm I M ℝ 1) (om : SmoothForm I M ℝ k) (x : M)
    (v : Fin (1 + k) → TangentSpace I x)
    (h0 : α.1 x ![v 0] = 1)
    (hrest : ∀ j : Fin k, α.1 x ![v (Fin.natAdd 1 j)] = 0) :
    (SmoothForm.wedge α om).1 x v = om.1 x (fun j : Fin k => v (Fin.natAdd 1 j)) := by
  classical
  rw [SmoothForm.wedge_apply]
  let eFin : Fin (k + 1) ≃ Fin (1 + k) := finCongr (Nat.add_comm k 1)
  have heFin0 : eFin 0 = 0 := Fin.ext rfl
  have heFinS : ∀ j : Fin k, eFin j.succ = Fin.natAdd 1 j := fun j =>
    Fin.ext (by simp [eFin, Fin.natAdd, Nat.add_comm])
  let ePerm : Equiv.Perm (Fin (1 + k)) ≃ Fin (k + 1) × Equiv.Perm (Fin k) :=
    (Equiv.permCongr eFin.symm).trans Equiv.Perm.decomposeFin
  have hsum :
      ∑ σ : Equiv.Perm (Fin (1 + k)),
        Equiv.Perm.sign σ •
          (α.1 x (fun j : Fin 1 => v (σ (Fin.castAdd k j))) *
            om.1 x (fun j : Fin k => v (σ (Fin.natAdd 1 j)))) =
      ∑ p : Fin (k + 1) × Equiv.Perm (Fin k),
        Equiv.Perm.sign (ePerm.symm p) •
          (α.1 x (fun j : Fin 1 => v (ePerm.symm p (Fin.castAdd k j))) *
            om.1 x (fun j : Fin k => v (ePerm.symm p (Fin.natAdd 1 j)))) :=
    (Equiv.sum_comp ePerm.symm _).symm
  rw [hsum, Fintype.sum_prod_type]
  have hzero : ∀ i : Fin (k + 1), i ≠ 0 →
      ∑ τ : Equiv.Perm (Fin k),
        Equiv.Perm.sign (ePerm.symm (i, τ)) •
          (α.1 x (fun j : Fin 1 => v (ePerm.symm (i, τ) (Fin.castAdd k j))) *
            om.1 x (fun j : Fin k => v (ePerm.symm (i, τ) (Fin.natAdd 1 j)))) = 0 := by
    intro i hi
    refine Finset.sum_eq_zero fun τ _ => ?_
    obtain ⟨j₀, rfl⟩ := Fin.exists_succ_eq.mpr hi
    have harg : (fun j : Fin 1 => v (ePerm.symm (j₀.succ, τ) (Fin.castAdd k j))) =
        ![v (Fin.natAdd 1 j₀)] := by
      ext j; rw [Subsingleton.elim j 0]
      have h0eq : (Fin.castAdd k (0 : Fin 1) : Fin (1 + k)) = eFin 0 := Fin.ext rfl
      rw [h0eq]
      simp [ePerm, Equiv.Perm.decomposeFin_symm_apply_zero, heFinS]
    rw [harg, hrest j₀, zero_mul, smul_zero]
  rw [Finset.sum_eq_single (0 : Fin (k + 1)) (fun i _ hi => hzero i hi)
    (fun h => absurd (Finset.mem_univ _) h)]
  have hterm : ∀ τ : Equiv.Perm (Fin k),
      Equiv.Perm.sign (ePerm.symm (0, τ)) •
        (α.1 x (fun j : Fin 1 => v (ePerm.symm (0, τ) (Fin.castAdd k j))) *
          om.1 x (fun j : Fin k => v (ePerm.symm (0, τ) (Fin.natAdd 1 j)))) =
      om.1 x (fun j : Fin k => v (Fin.natAdd 1 j)) := by
    intro τ
    have hsign : Equiv.Perm.sign (ePerm.symm (0, τ)) = Equiv.Perm.sign τ := by
      change Equiv.Perm.sign (Equiv.permCongr eFin (Equiv.Perm.decomposeFin.symm (0, τ))) = _
      rw [Equiv.Perm.sign_permCongr, perm_decompose_zero_sign]
    have hα : (fun j : Fin 1 => v (ePerm.symm (0, τ) (Fin.castAdd k j))) = ![v 0] := by
      ext j; rw [Subsingleton.elim j 0]
      have h0eq : (Fin.castAdd k (0 : Fin 1) : Fin (1 + k)) = eFin 0 := Fin.ext rfl
      have h0s : eFin.symm 0 = 0 := eFin.symm_apply_eq.mpr heFin0.symm
      rw [h0eq]
      simp [ePerm, h0s, Equiv.Perm.decomposeFin_symm_apply_zero, heFin0]
    have hom : (fun j : Fin k => v (ePerm.symm (0, τ) (Fin.natAdd 1 j))) =
        (fun j : Fin k => v (Fin.natAdd 1 j)) ∘ τ := by
      ext j
      have hj : eFin.symm (Fin.natAdd 1 j) = j.succ := eFin.symm_apply_eq.mpr (heFinS j).symm
      simp only [ePerm, Equiv.symm_trans_apply, Equiv.permCongr_symm, Equiv.permCongr_apply,
        Equiv.symm_symm, hj, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
        Equiv.refl_apply, heFinS, Function.comp_apply]
    have hperm : om.1 x ((fun j : Fin k => v (Fin.natAdd 1 j)) ∘ τ) =
        Equiv.Perm.sign τ • om.1 x (fun j : Fin k => v (Fin.natAdd 1 j)) :=
      (om.1 x).toAlternatingMap.map_perm (fun j : Fin k => v (Fin.natAdd 1 j)) τ
    rw [hsign, hα, h0, one_mul, hom, hperm, ← mul_smul, Int.units_mul_self, one_smul]
  rw [Finset.sum_congr rfl fun τ _ => hterm τ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, smul_eq_mul, nsmul_eq_mul]
  field_simp [hfac]

private abbrev RN (n : ℕ) := Fin n → ℝ
private noncomputable abbrev IN (n : ℕ) : ModelWithCorners ℝ (RN n) (RN n) := 𝓘(ℝ, RN n)

private noncomputable def rnCoord (n : ℕ) (i : Fin n) : SmoothForm (IN n) (RN n) ℝ 0 :=
  SmoothForm.ofFunction ⟨fun x => x i,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contMDiff⟩

private noncomputable def rnd (n : ℕ) (i : Fin n) : SmoothForm (IN n) (RN n) ℝ 1 :=
  mextDerivₗ (IN n) 0 (rnCoord n i)

private noncomputable def rnQuad (n : ℕ) (i j : Fin n) : SmoothForm (IN n) (RN n) ℝ 1 :=
  SmoothForm.wedge (rnCoord n i) (rnd n j)

private noncomputable def rnBasis (n : ℕ) (i : Fin n) : TangentSpace (IN n) (0 : RN n) :=
  (NormedSpace.fromTangentSpace (0 : RN n)).symm (Pi.single i 1)

private theorem rnd_apply (n : ℕ) (i : Fin n) (x : RN n) (v : TangentSpace (IN n) x) :
    (rnd n i).1 x ![v] = (NormedSpace.fromTangentSpace x v) i := by
  rw [rnd, mextDerivₗ_zero_apply]
  have hfun : (fun y : RN n => (rnCoord n i).1 y 0) = fun y => y i := by
    funext y; exact congrFun (SmoothForm.ofFunction_apply_zero (I := IN n)
      ⟨fun z : RN n => z i,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contMDiff⟩) y
  rw [hfun]
  have hf : fderiv ℝ (fun y : RN n => y i) x =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.fderiv
  simp [mvfderiv, mfderiv_eq_fderiv, hf]

private theorem rnd_rnBasis (n : ℕ) (i j : Fin n) :
    (rnd n i).1 0 ![rnBasis n j] = if i = j then 1 else 0 := by
  rw [rnd_apply, rnBasis, (NormedSpace.fromTangentSpace (0 : RN n)).apply_symm_apply,
    Pi.single_apply]

private theorem rnQuad_at_zero (n : ℕ) (i j : Fin n) : (rnQuad n i j).1 0 = 0 := by
  ext v
  rw [rnQuad, SmoothForm.wedge_apply]
  have h0 : (rnCoord n i).1 0 0 = 0 :=
    congrFun (SmoothForm.ofFunction_apply_zero (I := IN n)
      ⟨fun z : RN n => z i,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contMDiff⟩) 0
  have h0' : ∀ w : Fin 0 → TangentSpace (IN n) (0 : RN n), (rnCoord n i).1 0 w = 0 := fun w => by
    rw [Subsingleton.elim w 0]; exact h0
  simp [h0']

private theorem mextDeriv_rnQuad (n : ℕ) (i j : Fin n) :
    mextDerivₗ (IN n) 1 (rnQuad n i j) = SmoothForm.wedge (rnd n i) (rnd n j) := by
  refine Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
  rw [mextDerivₗ_apply, rnQuad, SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply]
  have hd : mextDeriv (rnd n j).1 = 0 := by
    rw [rnd, mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]
  have hwr : RoughForm.wedge (rnCoord n i).1 (0 : RoughForm (IN n) (RN n) ℝ 2) = 0 := by
    change RoughForm.wedge (rnCoord n i).1 (0 : SmoothForm (IN n) (RN n) ℝ 2).1 =
      (0 : SmoothForm (IN n) (RN n) ℝ 2).1
    rw [← SmoothForm.coe_wedge, map_zero]
  rw [hd, hwr, ← mextDerivₗ_apply (IN n) 0 (rnCoord n i), ← SmoothForm.coe_wedge]
  simp [rnd]

private theorem mextDeriv_rnd (n : ℕ) (i : Fin n) : mextDerivₗ (IN n) 1 (rnd n i) = 0 := by
  refine Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
  rw [mextDerivₗ_apply, rnd, mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]
  rfl

private theorem wedge_self_one (n : ℕ) (α : SmoothForm (IN n) (RN n) ℝ 1) :
    SmoothForm.wedge α α = 0 := by
  refine Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
  have h := SmoothForm.wedge_comm α α x v
  have hneg : (SmoothForm.wedge α α).1 x v = -(SmoothForm.wedge α α).1 x v := by
    simpa using h
  change (SmoothForm.wedge α α).1 x v = (0 : ℝ)
  linarith

private theorem wedge_two_same (n : ℕ) (i j : Fin n) :
    SmoothForm.wedge (SmoothForm.wedge (rnd n i) (rnd n j))
      (SmoothForm.wedge (rnd n i) (rnd n j)) = 0 := by
  have hassoc1 : SmoothForm.wedge (SmoothForm.wedge (rnd n i) (rnd n j))
      (SmoothForm.wedge (rnd n i) (rnd n j)) =
      SmoothForm.wedge (rnd n i)
        (SmoothForm.wedge (rnd n j) (SmoothForm.wedge (rnd n i) (rnd n j))) :=
    Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun w => by
      simpa using SmoothForm.wedge_assoc_apply (rnd n i) (rnd n j)
        (SmoothForm.wedge (rnd n i) (rnd n j)) y w)
  have hcomm : SmoothForm.wedge (rnd n j) (SmoothForm.wedge (rnd n i) (rnd n j)) =
      SmoothForm.wedge (SmoothForm.wedge (rnd n i) (rnd n j)) (rnd n j) :=
    Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun w => by
      simpa using SmoothForm.wedge_comm (rnd n j) (SmoothForm.wedge (rnd n i) (rnd n j)) y w)
  have hassoc2 : SmoothForm.wedge (SmoothForm.wedge (rnd n i) (rnd n j)) (rnd n j) =
      SmoothForm.wedge (rnd n i) (SmoothForm.wedge (rnd n j) (rnd n j)) :=
    Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun w => by
      simpa using SmoothForm.wedge_assoc_apply (rnd n i) (rnd n j) (rnd n j) y w)
  rw [hassoc1, hcomm, hassoc2, wedge_self_one, map_zero, map_zero]

private theorem eval_wedge_0123 (n : ℕ) (i₀ i₁ i₂ i₃ : Fin n)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    (SmoothForm.wedge (SmoothForm.wedge (rnd n i₀) (rnd n i₁))
      (SmoothForm.wedge (rnd n i₂) (rnd n i₃))).1 0
        ![rnBasis n i₀, rnBasis n i₁, rnBasis n i₂, rnBasis n i₃] = 1 := by
  have hassoc : SmoothForm.wedge (SmoothForm.wedge (rnd n i₀) (rnd n i₁))
      (SmoothForm.wedge (rnd n i₂) (rnd n i₃)) =
      SmoothForm.wedge (rnd n i₀)
        (SmoothForm.wedge (rnd n i₁) (SmoothForm.wedge (rnd n i₂) (rnd n i₃))) :=
    Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun w => by
      simpa using SmoothForm.wedge_assoc_apply (rnd n i₀) (rnd n i₁)
        (SmoothForm.wedge (rnd n i₂) (rnd n i₃)) y w)
  rw [hassoc]
  have hstep1 := wedge_one_eval_eq_of_ortho (IN n) 3 (rnd n i₀)
    (SmoothForm.wedge (rnd n i₁) (SmoothForm.wedge (rnd n i₂) (rnd n i₃))) 0
    ![rnBasis n i₀, rnBasis n i₁, rnBasis n i₂, rnBasis n i₃]
    (by simp [rnd_rnBasis])
    (fun j => by fin_cases j <;> simp [Fin.natAdd, rnd_rnBasis, h01, h02, h03])
  rw [hstep1]
  have hv1 : (fun j : Fin 3 =>
      (![rnBasis n i₀, rnBasis n i₁, rnBasis n i₂, rnBasis n i₃] : Fin 4 → _) (Fin.natAdd 1 j)) =
      ![rnBasis n i₁, rnBasis n i₂, rnBasis n i₃] := by ext j; fin_cases j <;> rfl
  rw [hv1]
  have hstep2 := wedge_one_eval_eq_of_ortho (IN n) 2 (rnd n i₁)
    (SmoothForm.wedge (rnd n i₂) (rnd n i₃)) 0
    ![rnBasis n i₁, rnBasis n i₂, rnBasis n i₃]
    (by simp [rnd_rnBasis])
    (fun j => by fin_cases j <;> simp [Fin.natAdd, rnd_rnBasis, h12, h13])
  rw [hstep2]
  have hv2 : (fun j : Fin 2 =>
      (![rnBasis n i₁, rnBasis n i₂, rnBasis n i₃] : Fin 3 → _) (Fin.natAdd 1 j)) =
      ![rnBasis n i₂, rnBasis n i₃] := by ext j; fin_cases j <;> rfl
  rw [hv2, SmoothForm.wedge_apply_one_one, rnd_rnBasis, rnd_rnBasis, rnd_rnBasis, rnd_rnBasis]
  simp [h23]

private noncomputable def r5ContactA : SmoothForm (IN 5) (RN 5) ℝ 1 :=
  rnd 5 4 + rnQuad 5 0 1 + rnQuad 5 2 3

private noncomputable def r5SymplA : SmoothForm (IN 5) (RN 5) ℝ 1 :=
  rnQuad 5 0 1 + rnQuad 5 2 3

private theorem d_r5SymplA :
    mextDerivₗ (IN 5) 1 r5SymplA =
      SmoothForm.wedge (rnd 5 0) (rnd 5 1) + SmoothForm.wedge (rnd 5 2) (rnd 5 3) := by
  rw [r5SymplA, map_add, mextDeriv_rnQuad, mextDeriv_rnQuad]

private theorem d_r5ContactA :
    mextDerivₗ (IN 5) 1 r5ContactA =
      SmoothForm.wedge (rnd 5 0) (rnd 5 1) + SmoothForm.wedge (rnd 5 2) (rnd 5 3) := by
  rw [r5ContactA, map_add, map_add, mextDeriv_rnd, zero_add, mextDeriv_rnQuad, mextDeriv_rnQuad]

private theorem d_r5SymplA_wedge_self :
    SmoothForm.wedge (mextDerivₗ (IN 5) 1 r5SymplA) (mextDerivₗ (IN 5) 1 r5SymplA) =
      (2 : ℝ) • SmoothForm.wedge (SmoothForm.wedge (rnd 5 0) (rnd 5 1))
        (SmoothForm.wedge (rnd 5 2) (rnd 5 3)) := by
  rw [d_r5SymplA]
  simp only [map_add, LinearMap.add_apply, wedge_two_same, zero_add, add_zero]
  have hcomm : SmoothForm.wedge (SmoothForm.wedge (rnd 5 2) (rnd 5 3))
      (SmoothForm.wedge (rnd 5 0) (rnd 5 1)) =
      SmoothForm.wedge (SmoothForm.wedge (rnd 5 0) (rnd 5 1))
        (SmoothForm.wedge (rnd 5 2) (rnd 5 3)) :=
    Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => by
      have h := SmoothForm.wedge_comm (SmoothForm.wedge (rnd 5 2) (rnd 5 3))
        (SmoothForm.wedge (rnd 5 0) (rnd 5 1)) x v
      simpa [show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num] using h)
  rw [hcomm, two_smul]

private theorem csTriple_r5_eval :
    (csTriple (IN 5) (rnd 5 4) r5SymplA r5SymplA).1 0
      ![rnBasis 5 4, rnBasis 5 0, rnBasis 5 1, rnBasis 5 2, rnBasis 5 3] = 2 := by
  rw [csTriple_def, d_r5SymplA_wedge_self, map_smul]
  let om4 : SmoothForm (IN 5) (RN 5) ℝ 4 :=
    SmoothForm.wedge (SmoothForm.wedge (rnd 5 0) (rnd 5 1))
      (SmoothForm.wedge (rnd 5 2) (rnd 5 3))
  change (2 : ℝ) * (SmoothForm.wedge (rnd 5 4) om4).1 0
    ![rnBasis 5 4, rnBasis 5 0, rnBasis 5 1, rnBasis 5 2, rnBasis 5 3] = 2
  have hstep := wedge_one_eval_eq_of_ortho (IN 5) 4 (rnd 5 4) om4 0
    ![rnBasis 5 4, rnBasis 5 0, rnBasis 5 1, rnBasis 5 2, rnBasis 5 3]
    (by simp [rnd_rnBasis])
    (fun j => by fin_cases j <;> simp [Fin.natAdd, rnd_rnBasis])
  rw [hstep]
  have hv : (fun j : Fin 4 =>
      (![rnBasis 5 4, rnBasis 5 0, rnBasis 5 1, rnBasis 5 2, rnBasis 5 3] : Fin 5 → _)
        (Fin.natAdd 1 j)) =
      ![rnBasis 5 0, rnBasis 5 1, rnBasis 5 2, rnBasis 5 3] := by ext j; fin_cases j <;> rfl
  rw [hv, eval_wedge_0123 5 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), mul_one]

private theorem csTriple_r5ContactA_eval :
    (csTriple (IN 5) r5ContactA r5ContactA r5ContactA).1 0
      ![rnBasis 5 4, rnBasis 5 0, rnBasis 5 1, rnBasis 5 2, rnBasis 5 3] = 2 := by
  have hEq : csTriple (IN 5) r5ContactA r5ContactA r5ContactA =
      csTriple (IN 5) (rnd 5 4) r5SymplA r5SymplA +
      SmoothForm.wedge (rnQuad 5 0 1)
        (SmoothForm.wedge (mextDerivₗ (IN 5) 1 r5SymplA) (mextDerivₗ (IN 5) 1 r5SymplA)) +
      SmoothForm.wedge (rnQuad 5 2 3)
        (SmoothForm.wedge (mextDerivₗ (IN 5) 1 r5SymplA) (mextDerivₗ (IN 5) 1 r5SymplA)) := by
    rw [csTriple_def, csTriple_def, d_r5ContactA, ← d_r5SymplA, r5ContactA]
    simp only [map_add, LinearMap.add_apply]
  have hvanish : ∀ (i j : Fin 5) (om : SmoothForm (IN 5) (RN 5) ℝ 4)
      (v : Fin (1 + 4) → TangentSpace (IN 5) (0 : RN 5)),
      (SmoothForm.wedge (rnQuad 5 i j) om).1 0 v = 0 := fun i j om v => by
    rw [SmoothForm.wedge_apply]
    simp [rnQuad_at_zero]
  rw [hEq]
  change (csTriple (IN 5) (rnd 5 4) r5SymplA r5SymplA).1 0 _ +
    (SmoothForm.wedge (rnQuad 5 0 1) _).1 0 _ + (SmoothForm.wedge (rnQuad 5 2 3) _).1 0 _ = 2
  rw [csTriple_r5_eval, hvanish, hvanish, add_zero, add_zero]

/-- On `ℝ⁵`, the pulled-back single-Weyl 4+1d Chern–Simons 5-form `weylCSForm (q • A) trRR`
vanishes for all smooth forms `A, trRR` if and only if `q = 0` (`arxiv.tex:298–302`). -/
theorem weylCSForm_pullback_eq_zero_iff (q : ℤ) :
    (∀ (A : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 1)
        (trRR : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 4),
      weylCSForm 𝓘(ℝ, Fin 5 → ℝ) ((q : ℝ) • A) trRR = 0) ↔ q = 0 := by
  refine ⟨fun h => ?_, fun hq A trRR => by
    subst hq; simp [weylCSForm_def, csTriple_def]⟩
  have h0 := congrArg (fun om : SmoothForm (IN 5) (RN 5) ℝ 5 =>
    om.1 0 ![rnBasis 5 4, rnBasis 5 0, rnBasis 5 1, rnBasis 5 2, rnBasis 5 3])
    (h r5ContactA 0)
  rw [weylCSForm_pullback_charge, map_zero, smul_zero, add_zero] at h0
  change ((1 / (2 * (4 * Real.pi ^ 2))) * ((q : ℝ) ^ 3 / 3)) *
      (csTriple (IN 5) r5ContactA r5ContactA r5ContactA).1 0 _ = 0 at h0
  rw [csTriple_r5ContactA_eval] at h0
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc : (1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3) * 2 ≠ 0 := by positivity
  have hq3 : (q : ℝ) ^ 3 = 0 :=
    (mul_eq_zero.mp (by linarith :
      ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3) * 2) * (q : ℝ) ^ 3 = 0)).resolve_left hc
  exact_mod_cast (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hq3

private noncomputable def r4ConstOne : SmoothForm (IN 4) (RN 4) ℝ 0 :=
  SmoothForm.ofFunction ⟨fun _ => (1 : ℝ), contMDiff_const⟩

private noncomputable def r4SymplA : SmoothForm (IN 4) (RN 4) ℝ 1 :=
  rnQuad 4 0 1 + rnQuad 4 2 3

private theorem wedge_const_one_r4 (om : SmoothForm (IN 4) (RN 4) ℝ 4) :
    SmoothForm.wedge r4ConstOne om = om := by
  refine Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
  have h1 := congrFun (SmoothForm.ofFunction_apply_zero (I := IN 4)
    ⟨fun _ => (1 : ℝ), contMDiff_const⟩) x
  rw [SmoothForm.wedge_apply]
  have h1' : ∀ w : Fin 0 → TangentSpace (IN 4) x, r4ConstOne.1 x w = 1 :=
    fun w => by rw [Subsingleton.elim w 0]; exact h1
  simp only [h1', one_mul, Nat.factorial_zero, smul_eq_mul]
  have hterm : ∀ σ : Equiv.Perm (Fin (0 + 4)),
      Equiv.Perm.sign σ • om.1 x (fun j : Fin 4 => v (σ (Fin.natAdd 0 j))) = om.1 x v := by
    intro σ
    have hcomp : (fun j : Fin 4 => v (σ (Fin.natAdd 0 j))) = v ∘ σ := by
      ext j; exact congrArg (fun idx => v (σ idx)) (Fin.ext (Nat.zero_add j.val))
    rw [hcomp]
    change Equiv.Perm.sign σ • (om.1 x).toAlternatingMap (v ∘ σ) = (om.1 x).toAlternatingMap v
    rw [(om.1 x).toAlternatingMap.map_perm v σ, ← mul_smul, Int.units_mul_self, one_smul]
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h24]; ring

private theorem d_r4SymplA_wedge_self :
    SmoothForm.wedge (mextDerivₗ (IN 4) 1 r4SymplA) (mextDerivₗ (IN 4) 1 r4SymplA) =
      (2 : ℝ) • SmoothForm.wedge (SmoothForm.wedge (rnd 4 0) (rnd 4 1))
        (SmoothForm.wedge (rnd 4 2) (rnd 4 3)) := by
  have hdA : mextDerivₗ (IN 4) 1 r4SymplA =
      SmoothForm.wedge (rnd 4 0) (rnd 4 1) + SmoothForm.wedge (rnd 4 2) (rnd 4 3) := by
    rw [r4SymplA, map_add, mextDeriv_rnQuad, mextDeriv_rnQuad]
  rw [hdA]
  simp only [map_add, LinearMap.add_apply, wedge_two_same, zero_add, add_zero]
  have hcomm : SmoothForm.wedge (SmoothForm.wedge (rnd 4 2) (rnd 4 3))
      (SmoothForm.wedge (rnd 4 0) (rnd 4 1)) =
      SmoothForm.wedge (SmoothForm.wedge (rnd 4 0) (rnd 4 1))
        (SmoothForm.wedge (rnd 4 2) (rnd 4 3)) :=
    Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => by
      have hc := SmoothForm.wedge_comm (SmoothForm.wedge (rnd 4 2) (rnd 4 3))
        (SmoothForm.wedge (rnd 4 0) (rnd 4 1)) x v
      simpa [show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num] using hc)
  rw [hcomm, two_smul]

private theorem weylBoundaryForm_r4_eval (q : ℤ) :
    (weylBoundaryForm (IN 4) ((q : ℝ) • r4ConstOne) ((q : ℝ) • r4SymplA) 0).1 0
        ![rnBasis 4 0, rnBasis 4 1, rnBasis 4 2, rnBasis 4 3] =
      ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3)) * ((q : ℝ) ^ 3 * 2) := by
  have h1 : mextDerivₗ (IN 4) 1 ((q : ℝ) • r4SymplA) = (q : ℝ) • mextDerivₗ (IN 4) 1 r4SymplA :=
    map_smul _ _ _
  have h2 : SmoothForm.wedge (mextDerivₗ (IN 4) 1 ((q : ℝ) • r4SymplA))
      (mextDerivₗ (IN 4) 1 ((q : ℝ) • r4SymplA)) =
      ((q : ℝ) ^ 2 * 2) • SmoothForm.wedge (SmoothForm.wedge (rnd 4 0) (rnd 4 1))
        (SmoothForm.wedge (rnd 4 2) (rnd 4 3)) := by
    rw [h1, map_smul, map_smul, LinearMap.smul_apply, d_r4SymplA_wedge_self, smul_smul, smul_smul]
    congr 1; ring
  have h3 : SmoothForm.wedge ((q : ℝ) • r4ConstOne)
      (SmoothForm.wedge (mextDerivₗ (IN 4) 1 ((q : ℝ) • r4SymplA))
        (mextDerivₗ (IN 4) 1 ((q : ℝ) • r4SymplA))) =
      ((q : ℝ) ^ 3 * 2) • SmoothForm.wedge (SmoothForm.wedge (rnd 4 0) (rnd 4 1))
        (SmoothForm.wedge (rnd 4 2) (rnd 4 3)) := by
    rw [h2, map_smul, map_smul, LinearMap.smul_apply, wedge_const_one_r4, smul_smul]
    congr 1; ring
  rw [weylBoundaryForm_def, h3, map_zero, smul_zero, add_zero]
  change ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3)) * (((q : ℝ) ^ 3 * 2) *
    (SmoothForm.wedge (SmoothForm.wedge (rnd 4 0) (rnd 4 1))
      (SmoothForm.wedge (rnd 4 2) (rnd 4 3))).1 0
        ![rnBasis 4 0, rnBasis 4 1, rnBasis 4 2, rnBasis 4 3]) = _
  rw [eval_wedge_0123 4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), mul_one]

/-- On `ℝ⁴`, the pulled-back boundary gauge variation `weylBoundaryForm (q • θ) (q • A) trRR`
(`arxiv.tex:269`, `299`) vanishes for all smooth forms `θ, A, trRR` if and only if `q = 0`. -/
theorem weylBoundaryForm_pullback_eq_zero_iff (q : ℤ) :
    (∀ (θ : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 0)
        (A : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1)
        (trRR : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 4),
      weylBoundaryForm 𝓘(ℝ, Fin 4 → ℝ) ((q : ℝ) • θ) ((q : ℝ) • A) trRR = 0) ↔ q = 0 := by
  refine ⟨fun h => ?_, fun hq θ A trRR => by subst hq; simp [weylBoundaryForm_def]⟩
  have h0 := congrArg (fun om : SmoothForm (IN 4) (RN 4) ℝ 4 =>
    om.1 0 ![rnBasis 4 0, rnBasis 4 1, rnBasis 4 2, rnBasis 4 3]) (h r4ConstOne r4SymplA 0)
  rw [weylBoundaryForm_r4_eval] at h0
  change ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3)) * ((q : ℝ) ^ 3 * 2) = 0 at h0
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc : (1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3) * 2 ≠ 0 := by positivity
  have hq3 : (q : ℝ) ^ 3 = 0 :=
    (mul_eq_zero.mp (by linarith :
      ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3) * 2) * (q : ℝ) ^ 3 = 0)).resolve_left hc
  exact_mod_cast (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hq3

/-- On `ℝ⁵`, the internal UV anomaly 5-form `internalUVAnomalyForm q A zT trRR`
(`eq:OmegaUVinternal`) vanishes for all smooth forms iff `q = 0`. -/
theorem internalUVAnomalyForm_eq_zero_iff (q : ℝ) :
    (∀ (A zT : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 1)
        (trRR : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 4),
      internalUVAnomalyForm 𝓘(ℝ, Fin 5 → ℝ) q A zT trRR = 0) ↔ q = 0 := by
  refine ⟨fun h => ?_, fun hq A zT trRR => by subst hq; simp [internalUVAnomalyForm_def]⟩
  have h0 := congrArg (fun om : SmoothForm (IN 5) (RN 5) ℝ 5 =>
    om.1 0 ![rnBasis 5 4, rnBasis 5 0, rnBasis 5 1, rnBasis 5 2, rnBasis 5 3])
    (h r5SymplA (rnd 5 4) 0)
  have hzzz : csTriple (IN 5) (rnd 5 4) (rnd 5 4) (rnd 5 4) = 0 := by
    rw [csTriple_def, mextDeriv_rnd, map_zero, map_zero]
  rw [internalUVAnomalyForm_def, hzzz, smul_zero, add_zero, map_zero, smul_zero, add_zero] at h0
  change (q / (2 * Real.pi) ^ 2) *
      (csTriple (IN 5) (rnd 5 4) r5SymplA r5SymplA).1 0 _ = 0 at h0
  rw [csTriple_r5_eval] at h0
  have hpi : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hq2 : q * (2 / (2 * Real.pi) ^ 2) = 0 := by
    have : q / (2 * Real.pi) ^ 2 * 2 = q * (2 / (2 * Real.pi) ^ 2) := by ring
    linarith
  exact (mul_eq_zero.mp hq2).resolve_right (div_ne_zero two_ne_zero hpi)

/-- On `ℝ⁵`, the crystalline UV anomaly 5-form `crystalUVAnomalyForm qc A zT` (`eq:OmegaUVsimp`)
vanishes for all smooth forms `A, zT` iff `qc = 0`. -/
theorem crystalUVAnomalyForm_eq_zero_iff (qc : ℝ) :
    (∀ (A zT : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 1),
      crystalUVAnomalyForm 𝓘(ℝ, Fin 5 → ℝ) qc A zT = 0) ↔ qc = 0 := by
  refine ⟨fun h => ?_, fun hqc A zT => by subst hqc; simp [crystalUVAnomalyForm_def]⟩
  have h0 := congrArg (fun om : SmoothForm (IN 5) (RN 5) ℝ 5 =>
    om.1 0 ![rnBasis 5 4, rnBasis 5 0, rnBasis 5 1, rnBasis 5 2, rnBasis 5 3])
    (h r5SymplA (rnd 5 4))
  have hzzz : csTriple (IN 5) (rnd 5 4) (rnd 5 4) (rnd 5 4) = 0 := by
    rw [csTriple_def, mextDeriv_rnd, map_zero, map_zero]
  have hzza : csTriple (IN 5) (rnd 5 4) (rnd 5 4) r5SymplA = 0 := by
    rw [csTriple_def, mextDeriv_rnd, map_zero, LinearMap.zero_apply, map_zero]
  rw [crystalUVAnomalyForm_def, hzzz, hzza, smul_zero, add_zero, smul_zero, add_zero] at h0
  change ((qc * Real.pi / 2) * (1 / (2 * Real.pi) ^ 2)) *
      (csTriple (IN 5) (rnd 5 4) r5SymplA r5SymplA).1 0 _ = 0 at h0
  rw [csTriple_r5_eval] at h0
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc : Real.pi / (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  have hmul : qc * (Real.pi / (2 * Real.pi) ^ 2) = 0 := by
    have : qc * Real.pi / 2 * (1 / (2 * Real.pi) ^ 2) * 2 = qc * (Real.pi / (2 * Real.pi) ^ 2) :=
      by ring
    linarith
  exact (mul_eq_zero.mp hmul).resolve_right hc

/-- On `ℝ⁴`, scaling `vortexPumpBoundaryForm` (`eq:phiIR` vs `eq:gaugequant`) by a real factor `c`
reproduces the form for all smooth `dβ, A_V` iff `c = 1`. -/
theorem vortexPumpBoundaryForm_scale_eq_self_iff (c : ℝ) :
    (∀ (dβ A_V : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1),
      c • vortexPumpBoundaryForm 𝓘(ℝ, Fin 4 → ℝ) dβ A_V =
        vortexPumpBoundaryForm 𝓘(ℝ, Fin 4 → ℝ) dβ A_V) ↔ c = 1 := by
  refine ⟨fun h => ?_, fun hc dβ A_V => by subst hc; simp⟩
  let A4 : SmoothForm (IN 4) (RN 4) ℝ 1 := rnd 4 1 + rnQuad 4 2 3
  have hdA4 : mextDerivₗ (IN 4) 1 A4 = SmoothForm.wedge (rnd 4 2) (rnd 4 3) := by
    rw [map_add, mextDeriv_rnd, zero_add, mextDeriv_rnQuad]
  have h0 := congrArg (fun om : SmoothForm (IN 4) (RN 4) ℝ 4 =>
    om.1 0 ![rnBasis 4 0, rnBasis 4 1, rnBasis 4 2, rnBasis 4 3]) (h (rnd 4 0) A4)
  have heval : (SmoothForm.wedge (rnd 4 0) (SmoothForm.wedge A4 (mextDerivₗ (IN 4) 1 A4))).1 0
      ![rnBasis 4 0, rnBasis 4 1, rnBasis 4 2, rnBasis 4 3] = 1 := by
    rw [hdA4]
    have hsplit : SmoothForm.wedge (rnd 4 0) (SmoothForm.wedge A4
        (SmoothForm.wedge (rnd 4 2) (rnd 4 3))) =
        SmoothForm.wedge (rnd 4 0) (SmoothForm.wedge (rnd 4 1)
          (SmoothForm.wedge (rnd 4 2) (rnd 4 3))) +
        SmoothForm.wedge (rnd 4 0) (SmoothForm.wedge (rnQuad 4 2 3)
          (SmoothForm.wedge (rnd 4 2) (rnd 4 3))) := by
      simp only [A4, map_add, LinearMap.add_apply]
    have hvan : (SmoothForm.wedge (rnd 4 0) (SmoothForm.wedge (rnQuad 4 2 3)
        (SmoothForm.wedge (rnd 4 2) (rnd 4 3)))).1 0
          ![rnBasis 4 0, rnBasis 4 1, rnBasis 4 2, rnBasis 4 3] = 0 := by
      have hstep := wedge_one_eval_eq_of_ortho (IN 4) 3 (rnd 4 0)
        (SmoothForm.wedge (rnQuad 4 2 3) (SmoothForm.wedge (rnd 4 2) (rnd 4 3))) 0
        ![rnBasis 4 0, rnBasis 4 1, rnBasis 4 2, rnBasis 4 3]
        (by simp [rnd_rnBasis])
        (fun j => by fin_cases j <;> simp [Fin.natAdd, rnd_rnBasis])
      rw [hstep, SmoothForm.wedge_apply]
      simp [rnQuad_at_zero]
    rw [hsplit]
    change (SmoothForm.wedge (rnd 4 0) _).1 0 _ + (SmoothForm.wedge (rnd 4 0) _).1 0 _ = 1
    rw [hvan, add_zero]
    have hassoc : SmoothForm.wedge (rnd 4 0)
        (SmoothForm.wedge (rnd 4 1) (SmoothForm.wedge (rnd 4 2) (rnd 4 3))) =
        SmoothForm.wedge (SmoothForm.wedge (rnd 4 0) (rnd 4 1))
          (SmoothForm.wedge (rnd 4 2) (rnd 4 3)) :=
      Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun w => by
        simpa using (SmoothForm.wedge_assoc_apply (rnd 4 0) (rnd 4 1)
          (SmoothForm.wedge (rnd 4 2) (rnd 4 3)) y w).symm)
    rw [hassoc, eval_wedge_0123 4 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
  rw [vortexPumpBoundaryForm_def] at h0
  change c * ((1 / (2 * (2 * Real.pi) ^ 2)) *
      (SmoothForm.wedge (rnd 4 0) (SmoothForm.wedge A4 (mextDerivₗ (IN 4) 1 A4))).1 0 _) =
    (1 / (2 * (2 * Real.pi) ^ 2)) *
      (SmoothForm.wedge (rnd 4 0) (SmoothForm.wedge A4 (mextDerivₗ (IN 4) 1 A4))).1 0 _ at h0
  rw [heval, mul_one] at h0
  have hpos : (1 / (2 * (2 * Real.pi) ^ 2)) ≠ 0 := by positivity
  exact mul_right_cancel₀ hpos (by simpa using h0)

end ConcreteFormWitnesses

/-! ## 2. General `(q_R, q_L)` UV Anomaly Pullback (`eq:OmegaUV`) and Multi-Node Cancellations -/

section GeneralPullbackAndMultiNode

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- General two-charge UV anomaly 5-form `Ω_UV(q_R, q_L)` (`eq:OmegaUV`, `arxiv.tex:1101–1106`). -/
noncomputable def generalUVAnomalyForm (qR qL : ℝ) (A zT : SmoothForm I M ℝ 1)
    (trRR : SmoothForm I M ℝ 4) : SmoothForm I M ℝ 5 :=
  ((1 / 2) * ((qR - qL) / (2 * Real.pi) ^ 2)) • csTriple I zT A A +
    ((1 / 2) * ((qR ^ 3 - qL ^ 3) / (3 * (2 * Real.pi) ^ 2))) • csTriple I zT zT zT +
    ((1 / 2) * ((qR ^ 2 - qL ^ 2) / (2 * Real.pi) ^ 2)) • csTriple I zT zT A +
    ((1 / 2) * ((qR - qL) / (96 * Real.pi ^ 2))) • SmoothForm.wedge zT trRR

theorem generalUVAnomalyForm_def (qR qL : ℝ) (A zT : SmoothForm I M ℝ 1)
    (trRR : SmoothForm I M ℝ 4) :
    generalUVAnomalyForm I qR qL A zT trRR =
      ((1 / 2) * ((qR - qL) / (2 * Real.pi) ^ 2)) • csTriple I zT A A +
        ((1 / 2) * ((qR ^ 3 - qL ^ 3) / (3 * (2 * Real.pi) ^ 2))) • csTriple I zT zT zT +
        ((1 / 2) * ((qR ^ 2 - qL ^ 2) / (2 * Real.pi) ^ 2)) • csTriple I zT zT A +
        ((1 / 2) * ((qR - qL) / (96 * Real.pi ^ 2))) • SmoothForm.wedge zT trRR := (rfl)

/-- Exact pullback of `diracCSForm` under `A_R = A + q_R z̃`, `A_L = A + q_L z̃` (`eq:OmegaUV`,
`arxiv.tex:1099–1106`) up to an exact 5-form. -/
theorem diracCSForm_general_pullback (qR qL : ℝ) (A zT : SmoothForm I M ℝ 1)
    (trRR : SmoothForm I M ℝ 4) :
    diracCSForm I (A + qR • zT) (A + qL • zT) trRR =
      generalUVAnomalyForm I qR qL A zT trRR +
        mextDerivₗ I 4 (
          ((qR - qL) / (3 * (2 * Real.pi) ^ 2)) •
              SmoothForm.wedge zT (SmoothForm.wedge A (mextDerivₗ I 1 A)) +
            ((qR ^ 2 - qL ^ 2) / (6 * (2 * Real.pi) ^ 2)) •
              SmoothForm.wedge zT (SmoothForm.wedge A (mextDerivₗ I 1 zT))) := by
  have hcube (q : ℝ) : csTriple I (A + q • zT) (A + q • zT) (A + q • zT) =
      csTriple I A A A + (2 * q) • csTriple I A A zT + (q ^ 2) • csTriple I A zT zT +
      q • csTriple I zT A A + (2 * q ^ 2) • csTriple I zT zT A +
      (q ^ 3) • csTriple I zT zT zT := by
    have hsw1 : SmoothForm.wedge A (SmoothForm.wedge (mextDerivₗ I 1 zT) (mextDerivₗ I 1 A)) =
        SmoothForm.wedge A (SmoothForm.wedge (mextDerivₗ I 1 A) (mextDerivₗ I 1 zT)) := by
      rw [← csTriple_def, ← csTriple_def, csTriple_swap]
    have hsw2 : SmoothForm.wedge zT (SmoothForm.wedge (mextDerivₗ I 1 A) (mextDerivₗ I 1 zT)) =
        SmoothForm.wedge zT (SmoothForm.wedge (mextDerivₗ I 1 zT) (mextDerivₗ I 1 A)) := by
      rw [← csTriple_def, ← csTriple_def, csTriple_swap]
    simp only [csTriple_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hsw1, hsw2]
    module
  rw [diracCSForm_eq, generalUVAnomalyForm, map_add, map_smul, map_smul,
    ← csTriple_sub_swap_exact I A zT A, ← csTriple_sub_swap_exact I A zT zT, hcube qR, hcube qL,
    show A + qR • zT - (A + qL • zT) = (qR - qL) • zT by module, map_smul, LinearMap.smul_apply,
    smul_smul, csTriple_swap I A zT A, csTriple_swap I zT A zT]
  have hc1 : (1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (2 * (qR - qL)) =
      (qR - qL) / (3 * (2 * Real.pi) ^ 2) := by ring
  have hc2 : (1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (qR ^ 2 - qL ^ 2) =
      (qR ^ 2 - qL ^ 2) / (6 * (2 * Real.pi) ^ 2) := by ring
  have hc3 : (1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (qR - qL) +
      (qR - qL) / (3 * (2 * Real.pi) ^ 2) = (1 / 2) * ((qR - qL) / (2 * Real.pi) ^ 2) := by ring
  have hc4 : (1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (2 * (qR ^ 2 - qL ^ 2)) +
      (qR ^ 2 - qL ^ 2) / (6 * (2 * Real.pi) ^ 2) =
      (1 / 2) * ((qR ^ 2 - qL ^ 2) / (2 * Real.pi) ^ 2) := by ring
  have hc5 : (1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (qR ^ 3 - qL ^ 3) =
      (1 / 2) * ((qR ^ 3 - qL ^ 3) / (3 * (2 * Real.pi) ^ 2)) := by ring
  have hc6 : (1 / 2) * (1 / (96 * Real.pi ^ 2)) * (qR - qL) =
      (1 / 2) * ((qR - qL) / (96 * Real.pi ^ 2)) := by ring
  have hdiff :
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2)) •
        ((csTriple I A A A + (2 * qR) • csTriple I A A zT + qR ^ 2 • csTriple I A zT zT +
          qR • csTriple I zT A A + (2 * qR ^ 2) • csTriple I zT zT A +
          qR ^ 3 • csTriple I zT zT zT) -
        (csTriple I A A A + (2 * qL) • csTriple I A A zT + qL ^ 2 • csTriple I A zT zT +
          qL • csTriple I zT A A + (2 * qL ^ 2) • csTriple I zT zT A +
          qL ^ 3 • csTriple I zT zT zT)) =
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (2 * (qR - qL))) • csTriple I A A zT +
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (qR ^ 2 - qL ^ 2)) • csTriple I A zT zT +
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (qR - qL)) • csTriple I zT A A +
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (2 * (qR ^ 2 - qL ^ 2))) •
        csTriple I zT zT A +
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (qR ^ 3 - qL ^ 3)) •
        csTriple I zT zT zT := by module
  rw [hdiff, hc1, hc2, hc5, hc6, ← hc3, ← hc4]
  module

/-- **Spinel / Pairwise Dirac anomaly cancellation (`sec:spinel`, `arxiv.tex:1206–1210`)**:
two Dirac nodes with swapped symmetry charges `q_R¹ = q_L²` and `q_L¹ = q_R²` have identically
vanishing combined 4+1d UV anomaly `Ω_UV(q_R¹, q_L¹) + Ω_UV(q_R², q_L²) = 0`. -/
theorem twoDirac_swapped_anomaly_cancel (qR qL : ℝ) (A zT : SmoothForm I M ℝ 1)
    (trRR : SmoothForm I M ℝ 4) :
    generalUVAnomalyForm I qR qL A zT trRR + generalUVAnomalyForm I qL qR A zT trRR = 0 := by
  simp only [generalUVAnomalyForm]
  have h1 : (1 / 2) * ((qR - qL) / (2 * Real.pi) ^ 2) +
      (1 / 2) * ((qL - qR) / (2 * Real.pi) ^ 2) = 0 := by ring
  have h2 : (1 / 2) * ((qR ^ 3 - qL ^ 3) / (3 * (2 * Real.pi) ^ 2)) +
      (1 / 2) * ((qL ^ 3 - qR ^ 3) / (3 * (2 * Real.pi) ^ 2)) = 0 := by ring
  have h3 : (1 / 2) * ((qR ^ 2 - qL ^ 2) / (2 * Real.pi) ^ 2) +
      (1 / 2) * ((qL ^ 2 - qR ^ 2) / (2 * Real.pi) ^ 2) = 0 := by ring
  have h4 : (1 / 2) * ((qR - qL) / (96 * Real.pi ^ 2)) +
      (1 / 2) * ((qL - qR) / (96 * Real.pi ^ 2)) = 0 := by ring
  calc
    _ = ((1 / 2) * ((qR - qL) / (2 * Real.pi) ^ 2) +
          (1 / 2) * ((qL - qR) / (2 * Real.pi) ^ 2)) • csTriple I zT A A +
        ((1 / 2) * ((qR ^ 3 - qL ^ 3) / (3 * (2 * Real.pi) ^ 2)) +
          (1 / 2) * ((qL ^ 3 - qR ^ 3) / (3 * (2 * Real.pi) ^ 2))) • csTriple I zT zT zT +
        ((1 / 2) * ((qR ^ 2 - qL ^ 2) / (2 * Real.pi) ^ 2) +
          (1 / 2) * ((qL ^ 2 - qR ^ 2) / (2 * Real.pi) ^ 2)) • csTriple I zT zT A +
        ((1 / 2) * ((qR - qL) / (96 * Real.pi ^ 2)) +
          (1 / 2) * ((qL - qR) / (96 * Real.pi ^ 2))) • SmoothForm.wedge zT trRR := by module
    _ = 0 := by rw [h1, h2, h3, h4]; simp

/-- **TR-invariant 4-node Weyl semimetal anomaly cancellation (`sec:TinvariantWeyl`,
`arxiv.tex:1283`)**: two opposite-momentum Dirac pairs (`q_R² = -q_R¹`, `q_L² = -q_L¹`) cancel
identically in the layering, cubic, and gravitational terms, leaving only the dislocation term
`((q_R² - q_L²) / (2π)²) z̃ ∧ dz̃ ∧ dA` (which vanishes whenever `dz̃ = 0`). -/
theorem twoDirac_opposite_momentum_cancel (qR qL : ℝ) (A zT : SmoothForm I M ℝ 1)
    (trRR : SmoothForm I M ℝ 4) :
    generalUVAnomalyForm I qR qL A zT trRR + generalUVAnomalyForm I (-qR) (-qL) A zT trRR =
      ((qR ^ 2 - qL ^ 2) / (2 * Real.pi) ^ 2) • csTriple I zT zT A := by
  simp only [generalUVAnomalyForm]
  have h1 : (1 / 2) * ((qR - qL) / (2 * Real.pi) ^ 2) +
      (1 / 2) * ((-qR - -qL) / (2 * Real.pi) ^ 2) = 0 := by ring
  have h2 : (1 / 2) * ((qR ^ 3 - qL ^ 3) / (3 * (2 * Real.pi) ^ 2)) +
      (1 / 2) * (((-qR) ^ 3 - (-qL) ^ 3) / (3 * (2 * Real.pi) ^ 2)) = 0 := by ring
  have h3 : (1 / 2) * ((qR ^ 2 - qL ^ 2) / (2 * Real.pi) ^ 2) +
      (1 / 2) * (((-qR) ^ 2 - (-qL) ^ 2) / (2 * Real.pi) ^ 2) =
      (qR ^ 2 - qL ^ 2) / (2 * Real.pi) ^ 2 := by ring
  have h4 : (1 / 2) * ((qR - qL) / (96 * Real.pi ^ 2)) +
      (1 / 2) * ((-qR - -qL) / (96 * Real.pi ^ 2)) = 0 := by ring
  calc
    _ = ((1 / 2) * ((qR - qL) / (2 * Real.pi) ^ 2) +
          (1 / 2) * ((-qR - -qL) / (2 * Real.pi) ^ 2)) • csTriple I zT A A +
        ((1 / 2) * ((qR ^ 3 - qL ^ 3) / (3 * (2 * Real.pi) ^ 2)) +
          (1 / 2) * (((-qR) ^ 3 - (-qL) ^ 3) / (3 * (2 * Real.pi) ^ 2))) • csTriple I zT zT zT +
        ((1 / 2) * ((qR ^ 2 - qL ^ 2) / (2 * Real.pi) ^ 2) +
          (1 / 2) * (((-qR) ^ 2 - (-qL) ^ 2) / (2 * Real.pi) ^ 2)) • csTriple I zT zT A +
        ((1 / 2) * ((qR - qL) / (96 * Real.pi ^ 2)) +
          (1 / 2) * ((-qR - -qL) / (96 * Real.pi ^ 2))) • SmoothForm.wedge zT trRR := by module
    _ = _ := by rw [h1, h2, h3, h4]; simp

/-- Unquantized magnetic WSM Hall conductivity `(q_R - q_L) / (4π²) = (π - 2Q) / (4π²)`
vanishes continuously at `Q = π / 2` (`sec:TbrokenWeyl`, `arxiv.tex:1107–1116`). -/
theorem magneticWSM_hall_conductivity (Q : ℝ) :
    ((Real.pi - Q) - Q) / (4 * Real.pi ^ 2) = (Real.pi - 2 * Q) / (4 * Real.pi ^ 2) ∧
      ((Real.pi - Real.pi / 2) - Real.pi / 2) / (4 * Real.pi ^ 2) = 0 := by
  refine ⟨by ring, by ring⟩

end GeneralPullbackAndMultiNode

end Papers.arxiv_2508_19329
