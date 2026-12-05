module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Basic
public import Papers.arxiv_2508_10540.CanonicalCurrents
public import Papers.arxiv_2508_10540.CurrentJetExpansion
public import Papers.arxiv_2508_10540.GaugeCanonicalCurrents
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.NoetherTheorems
public import Papers.arxiv_2508_10540.VariationalCalculus
public import Papers.arxiv_2508_10540.VariationalJet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Papers.arxiv_2508_10540.GaugeMetricCouplings

/-!
# Section 5 (Errata): Counterexamples to Eq. `\eqref{labo1}` (`main.tex:288`)

Exhibits two smooth, off-shell gauge-invariant non-abelian gauge theories refuting the two
typographical discrepancies in printed Eq. `\eqref{labo1}` (`main.tex:288`) of Nuno Barros e Sá,
*"Improper currents in theories with local invariance"* (`arXiv:2508.10540v1`), under standard Lean
axioms:

* `erratum_eq288_counterexample`: `2D` `𝔰𝔬(3)` Yang–Mills theory (`Cross.lieRing`, `D = 2`,
  `A = 3`, `N_m = 0`, `n = 1`, `m = 0`) where local gauge invariance holds identically off-shell for
  all smooth `A` and `ε`, yet `j_0^0(0) = -2` and `j_0^1(0) = 1` differ from every reading of the
  uncontracted `A_\mu^c` index printed in `\eqref{labo1}` (which should be `A_\nu^c`).
* `erratum_eq288_lie_index_counterexample`: `2D` `aff(1)` non-abelian BF gauge theory (`D = 2`,
  `A = 2`, `N_m = 2`, `n = 1`, `m = 0`) with `A_μ^c = A_ν^c` everywhere, where local gauge
  invariance holds identically off-shell for all smooth `A`, `χ`, and `ε`, yet `j_1^0(0) = -1`
  while printed `C^{1 b c} = 0` yields `0 ≠ -1`, refuting `C^{abc}` vs `C^{bca}` in `\eqref{labo1}`.

Source discrepancies: Both theorems are compiling counterexamples to `\eqref{labo1}`
(`main.tex:288`).
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open Matrix Topology Filter
open scoped ContDiff

/-! ### 1. General Non-Abelian `2D` Field Strength Variation on `JetFiber` -/

private def gmIdx {A N_m : ℕ} (b : Fin A) (ν : Fin 2) : Fin (A * 2 + N_m) :=
  Fin.castAdd N_m (finProdFinEquiv (b, ν))

private noncomputable def jetProjCLM (A N_m : ℕ) (K : Fin (A * 2 + N_m)) (k : Fin 2)
    (α : Fin k → Fin 2) : JetFiber 2 (A * 2 + N_m) 1 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ w K k α, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def jetYMFieldStrength {A N_m : ℕ} (C : Fin A → Fin A → Fin A → ℝ)
    (j : JetFiber 2 (A * 2 + N_m) 1) (d : Fin A) : ℝ :=
  j (gmIdx d 1) 1 (fun _ ↦ 0) - j (gmIdx d 0) 1 (fun _ ↦ 1) +
    ∑ e : Fin A, ∑ f : Fin A, C d e f *
      j (gmIdx e 0) 0 Fin.elim0 * j (gmIdx f 1) 0 Fin.elim0

private noncomputable def jetYMFieldStrengthDeriv {A N_m : ℕ} (C : Fin A → Fin A → Fin A → ℝ)
    (j : JetFiber 2 (A * 2 + N_m) 1) (d : Fin A) :
    JetFiber 2 (A * 2 + N_m) 1 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        v (gmIdx d 1) 1 (fun _ ↦ 0) - v (gmIdx d 0) 1 (fun _ ↦ 1) +
          ∑ e : Fin A, ∑ f : Fin A, C d e f *
            (v (gmIdx e 0) 0 Fin.elim0 * j (gmIdx f 1) 0 Fin.elim0 +
             j (gmIdx e 0) 0 Fin.elim0 * v (gmIdx f 1) 0 Fin.elim0)
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sub]
        rw [Finset.mul_sum]; refine congrArg₂ (· + ·) rfl ?_
        refine Finset.sum_congr rfl fun e _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by ring }

private theorem hasFDerivAt_jetYMFieldStrength {A N_m : ℕ} (C : Fin A → Fin A → Fin A → ℝ)
    (j : JetFiber 2 (A * 2 + N_m) 1) (d : Fin A) :
    HasFDerivAt (jetYMFieldStrength C · d) (jetYMFieldStrengthDeriv C j d) j := by
  have hL : HasFDerivAt
      (fun w : JetFiber 2 (A * 2 + N_m) 1 ↦
        w (gmIdx d 1) 1 (fun _ ↦ 0) - w (gmIdx d 0) 1 (fun _ ↦ 1))
      (jetProjCLM A N_m (gmIdx d 1) 1 (fun _ ↦ 0) -
        jetProjCLM A N_m (gmIdx d 0) 1 (fun _ ↦ 1)) j :=
    (jetProjCLM A N_m (gmIdx d 1) 1 (fun _ ↦ 0)).hasFDerivAt.sub
      (jetProjCLM A N_m (gmIdx d 0) 1 (fun _ ↦ 1)).hasFDerivAt
  have hQ : HasFDerivAt
      (fun w : JetFiber 2 (A * 2 + N_m) 1 ↦ ∑ e : Fin A, ∑ f : Fin A, C d e f *
        w (gmIdx e 0) 0 Fin.elim0 * w (gmIdx f 1) 0 Fin.elim0)
      (∑ e : Fin A, ∑ f : Fin A, C d e f •
        ((j (gmIdx f 1) 0 Fin.elim0 • jetProjCLM A N_m (gmIdx e 0) 0 Fin.elim0) +
         (j (gmIdx e 0) 0 Fin.elim0 • jetProjCLM A N_m (gmIdx f 1) 0 Fin.elim0))) j := by
    refine HasFDerivAt.fun_sum fun e _ ↦ HasFDerivAt.fun_sum fun f _ ↦ ?_
    have hp := (jetProjCLM A N_m (gmIdx e 0) 0 Fin.elim0).hasFDerivAt (x := j) |>.mul
      ((jetProjCLM A N_m (gmIdx f 1) 0 Fin.elim0).hasFDerivAt (x := j))
    refine ((hp.const_mul (C d e f)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [jetProjCLM, mul_assoc])).congr_fderiv ?_
    ext v; simp [jetProjCLM]; ring
  refine (hL.add hQ).congr_fderiv ?_
  ext v
  simp only [jetYMFieldStrengthDeriv, add_apply, sub_apply, sum_apply, smul_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, jetProjCLM]
  congr 1; refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ by ring

private theorem contDiff_top_jetYMFieldStrength {A N_m : ℕ} (C : Fin A → Fin A → Fin A → ℝ)
    (d : Fin A) : ContDiff ℝ ∞ (jetYMFieldStrength (N_m := N_m) C · d) := by
  have h1 : ContDiff ℝ ∞ (fun w : JetFiber 2 (A * 2 + N_m) 1 ↦
      w (gmIdx d 1) 1 (fun _ ↦ 0) - w (gmIdx d 0) 1 (fun _ ↦ 1)) :=
    (jetProjCLM A N_m (gmIdx d 1) 1 (fun _ ↦ 0)).contDiff.sub
      (jetProjCLM A N_m (gmIdx d 0) 1 (fun _ ↦ 1)).contDiff
  have h2 : ContDiff ℝ ∞ (fun w : JetFiber 2 (A * 2 + N_m) 1 ↦
      ∑ e : Fin A, ∑ f : Fin A, C d e f * w (gmIdx e 0) 0 Fin.elim0 *
        w (gmIdx f 1) 0 Fin.elim0) :=
    ContDiff.sum fun e _ ↦ ContDiff.sum fun f _ ↦
      (contDiff_const.mul (jetProjCLM A N_m (gmIdx e 0) 0 Fin.elim0).contDiff).mul
        (jetProjCLM A N_m (gmIdx f 1) 0 Fin.elim0).contDiff
  exact h1.add h2

private theorem jacobi_lieStructureConstants {A : ℕ} (𝔤 : Type*)
    [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis (Fin A) ℝ 𝔤) (d p q a : Fin A) :
    (∑ e : Fin A, lieStructureConstants 𝔤 b d e q * lieStructureConstants 𝔤 b e p a) +
      (∑ e : Fin A, lieStructureConstants 𝔤 b d p e * lieStructureConstants 𝔤 b e q a) =
      ∑ c : Fin A, lieStructureConstants 𝔤 b d c a * lieStructureConstants 𝔤 b c p q := by
  have hbr : ∀ x y : Fin A,
      ⁅b x, b y⁆ = ∑ e : Fin A, lieStructureConstants 𝔤 b e x y • b e := fun x y ↦ by
    conv_lhs => rw [← b.sum_repr ⁅b x, b y⁆]
    rfl
  have htriple : ∀ x y z : Fin A,
      b.repr ⁅b x, ⁅b y, b z⁆⁆ d =
        ∑ e : Fin A, lieStructureConstants 𝔤 b d x e * lieStructureConstants 𝔤 b e y z :=
    fun x y z ↦ by
      conv_lhs => rw [hbr y z]
      simp only [lie_sum, lie_smul, map_sum, map_smul, Finset.sum_apply', Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [mul_comm]; rfl
  have hj := congrArg (fun z : 𝔤 ↦ b.repr z d) (lie_jacobi (b p) (b q) (b a))
  simp only [map_add, map_zero, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply,
    htriple p q a, htriple q a p, htriple a p q] at hj
  have hs1 : ∀ e : Fin A,
      lieStructureConstants 𝔤 b d q e * lieStructureConstants 𝔤 b e a p =
      lieStructureConstants 𝔤 b d e q * lieStructureConstants 𝔤 b e p a := fun e ↦ by
    rw [lieStructureConstants_skew_right 𝔤 b d q e, lieStructureConstants_skew_right 𝔤 b e a p]
    ring
  have hs3 : ∀ e : Fin A,
      lieStructureConstants 𝔤 b d a e * lieStructureConstants 𝔤 b e p q =
      -(lieStructureConstants 𝔤 b d e a * lieStructureConstants 𝔤 b e p q) := fun e ↦ by
    rw [lieStructureConstants_skew_right 𝔤 b d a e]; ring
  simp_rw [hs1, hs3, Finset.sum_neg_distrib] at hj
  linarith

private theorem jetYMFieldStrength_gauge_variation {A N_m m : ℕ}
    (C : Fin A → Fin A → Fin A → ℝ) (hskew : ∀ x u v : Fin A, C x u v = -C x v u)
    (hjac : ∀ d p q a : Fin A, (∑ e : Fin A, C d e q * C e p a) +
      (∑ e : Fin A, C d p e * C e q a) = ∑ c : Fin A, C d c a * C c p q)
    {A_field : Fin A → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ}
    {φ_m : Fin N_m → EuclideanSpace ℝ (Fin 2) → ℝ}
    {f_m : SymCoeff 2 N_m A m} {ε : Fin A → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA : ∀ c ν, ContDiff ℝ ∞ (A_field c ν)) (hε : ∀ c, ContDiff ℝ ∞ (ε c))
    (d : Fin A) (y : EuclideanSpace ℝ (Fin 2)) :
    let cfg := gaugeMatterConfig A_field φ_m
    let δcfg := localSymmetryVariation (gaugeMatterSymCoeff 1 C A_field f_m) ε
    jetYMFieldStrengthDeriv C (jetProlongation cfg y) d (jetProlongation δcfg y) =
      ∑ c : Fin A, ∑ a : Fin A,
        C d c a * jetYMFieldStrength C (jetProlongation cfg y) c * ε a y := by
  intro cfg δcfg
  have hδA : ∀ b' ν', δcfg (gmIdx b' ν') = gaugeCovariantDeriv 1 C A_field ε ν' b' :=
    fun b' ν' ↦ funext fun z ↦
      localSymmetryVariation_gaugeMatterSymCoeff_gauge 1 C A_field f_m ε b' ν' z
  have hpd_δA : ∀ b' ν' μ, partialDeriv μ (δcfg (gmIdx b' ν')) y =
      partialDeriv μ (partialDeriv ν' (ε b')) y +
        ∑ c : Fin A, ∑ a : Fin A, C b' c a *
          (partialDeriv μ (A_field c ν') y * ε a y +
           A_field c ν' y * partialDeriv μ (ε a) y) := fun b' ν' μ ↦ by
    rw [hδA b' ν']
    have heq : gaugeCovariantDeriv 1 C A_field ε ν' b' = fun z ↦
        partialDeriv ν' (ε b') z + ∑ c : Fin A, ∑ a : Fin A,
          C b' c a * (A_field c ν' z * ε a z) := by
      ext z; rw [gaugeCovariantDeriv_apply, one_mul]
      congr 1; exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    rw [heq, partialDeriv_add μ
      ((contDiff_top_partialDeriv ν' (hε b')).differentiable (by simp) y)
      ((ContDiff.sum fun c _ ↦ ContDiff.sum fun a _ ↦
        contDiff_const.mul ((hA c ν').mul (hε a))).differentiable (by simp) y),
      partialDeriv_sum μ Finset.univ fun c _ ↦
        (ContDiff.sum fun a _ ↦ contDiff_const.mul ((hA c ν').mul (hε a))).differentiable
          (by simp) y]
    congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [partialDeriv_sum μ Finset.univ fun a _ ↦
      (contDiff_const.mul ((hA c ν').mul (hε a))).differentiable (by simp) y]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [partialDeriv_const_mul, partialDeriv_mul μ
      ((hA c ν').differentiable (by simp) y) ((hε a).differentiable (by simp) y)]
  have hj_val : ∀ b' ν', jetProlongation (n := 1) cfg y (gmIdx b' ν') 0 Fin.elim0 =
      A_field b' ν' y := fun b' ν' ↦ by
    change iteratedPartial Fin.elim0 (cfg (gmIdx b' ν')) y = _
    rw [iteratedPartial_zero_order]
    exact congrFun (gaugeMatterConfig_gauge A_field φ_m b' ν') y
  have hj_pd : ∀ b' ν' μ,
      jetProlongation (n := 1) cfg y (gmIdx b' ν') 1 (fun _ ↦ μ) =
        partialDeriv μ (A_field b' ν') y := fun b' ν' μ ↦ by
    change iteratedPartial (fun _ : Fin 1 ↦ μ) (cfg (gmIdx b' ν')) y = _
    rw [iteratedPartial_one]
    exact congrFun (congrArg (partialDeriv μ) (gaugeMatterConfig_gauge A_field φ_m b' ν')) y
  have hv_val : ∀ b' ν', jetProlongation (n := 1) δcfg y (gmIdx b' ν') 0 Fin.elim0 =
      partialDeriv ν' (ε b') y +
        ∑ c : Fin A, ∑ a : Fin A, C b' c a * A_field c ν' y * ε a y := fun b' ν' ↦ by
    change iteratedPartial Fin.elim0 (δcfg (gmIdx b' ν')) y = _
    rw [iteratedPartial_zero_order, hδA b' ν', gaugeCovariantDeriv_apply, one_mul]
  have hv_pd : ∀ b' ν' μ,
      jetProlongation (n := 1) δcfg y (gmIdx b' ν') 1 (fun _ ↦ μ) =
        partialDeriv μ (δcfg (gmIdx b' ν')) y := fun b' ν' μ ↦ by
    change iteratedPartial (fun _ : Fin 1 ↦ μ) (δcfg (gmIdx b' ν')) y = _
    rw [iteratedPartial_one]
  change jetProlongation (n := 1) δcfg y (gmIdx d 1) 1 (fun _ ↦ 0) -
      jetProlongation (n := 1) δcfg y (gmIdx d 0) 1 (fun _ ↦ 1) +
      ∑ e : Fin A, ∑ f : Fin A, C d e f *
        (jetProlongation (n := 1) δcfg y (gmIdx e 0) 0 Fin.elim0 *
          jetProlongation (n := 1) cfg y (gmIdx f 1) 0 Fin.elim0 +
         jetProlongation (n := 1) cfg y (gmIdx e 0) 0 Fin.elim0 *
          jetProlongation (n := 1) δcfg y (gmIdx f 1) 0 Fin.elim0) = _
  rw [hv_pd d 1 0, hv_pd d 0 1, hpd_δA d 1 0, hpd_δA d 0 1]
  simp only [hv_val, hj_val]
  have hcomm : partialDeriv 0 (partialDeriv 1 (ε d)) y =
      partialDeriv 1 (partialDeriv 0 (ε d)) y :=
    partialDeriv_comm 0 1 ((hε d).contDiffAt.of_le (by simp))
  have hlin : (partialDeriv 0 (partialDeriv 1 (ε d)) y + ∑ c : Fin A, ∑ a : Fin A,
        C d c a * (partialDeriv 0 (A_field c 1) y * ε a y +
          A_field c 1 y * partialDeriv 0 (ε a) y)) -
      (partialDeriv 1 (partialDeriv 0 (ε d)) y + ∑ c : Fin A, ∑ a : Fin A,
        C d c a * (partialDeriv 1 (A_field c 0) y * ε a y +
          A_field c 0 y * partialDeriv 1 (ε a) y)) =
      (∑ c : Fin A, ∑ a : Fin A, C d c a *
        (partialDeriv 0 (A_field c 1) y - partialDeriv 1 (A_field c 0) y) * ε a y) +
      (∑ c : Fin A, ∑ a : Fin A, C d c a * A_field c 1 y * partialDeriv 0 (ε a) y) -
      (∑ c : Fin A, ∑ a : Fin A, C d c a * A_field c 0 y * partialDeriv 1 (ε a) y) := by
    rw [hcomm]
    simp_rw [mul_add, mul_sub, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hdε : (∑ e : Fin A, ∑ f : Fin A, C d e f *
        (partialDeriv 0 (ε e) y * A_field f 1 y + A_field e 0 y * partialDeriv 1 (ε f) y)) +
      (∑ c : Fin A, ∑ a : Fin A, C d c a * A_field c 1 y * partialDeriv 0 (ε a) y) -
      (∑ c : Fin A, ∑ a : Fin A, C d c a * A_field c 0 y * partialDeriv 1 (ε a) y) = 0 := by
    have h1 : (∑ e : Fin A, ∑ f : Fin A, C d e f * (partialDeriv 0 (ε e) y * A_field f 1 y)) =
        -(∑ c : Fin A, ∑ a : Fin A, C d c a * A_field c 1 y * partialDeriv 0 (ε a) y) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hskew d a c]; ring
    have h2 : (∑ e : Fin A, ∑ f : Fin A, C d e f * (A_field e 0 y * partialDeriv 1 (ε f) y)) =
        ∑ c : Fin A, ∑ a : Fin A, C d c a * A_field c 0 y * partialDeriv 1 (ε a) y :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [mul_add, Finset.sum_add_distrib, h1, h2]; ring
  have hquad : (∑ e : Fin A, ∑ f : Fin A, C d e f *
        ((∑ c : Fin A, ∑ a : Fin A, C e c a * A_field c 0 y * ε a y) * A_field f 1 y +
         A_field e 0 y * (∑ c : Fin A, ∑ a : Fin A, C f c a * A_field c 1 y * ε a y))) =
      ∑ c : Fin A, ∑ a : Fin A, C d c a *
        (∑ p : Fin A, ∑ q : Fin A, C c p q * A_field p 0 y * A_field q 1 y) * ε a y := by
    have ht1 : (∑ e : Fin A, ∑ f : Fin A, C d e f *
          ((∑ p : Fin A, ∑ a : Fin A, C e p a * A_field p 0 y * ε a y) * A_field f 1 y)) =
        ∑ p : Fin A, ∑ q : Fin A, ∑ a : Fin A,
          (∑ e : Fin A, C d e q * C e p a) * A_field p 0 y * A_field q 1 y * ε a y := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      have hA1 : ∀ q : Fin A, (∑ e : Fin A, ∑ p : Fin A, ∑ a : Fin A,
            C d e q * (C e p a * A_field p 0 y * ε a y * A_field q 1 y)) =
          ∑ p : Fin A, ∑ a : Fin A, ∑ e : Fin A,
            C d e q * C e p a * A_field p 0 y * A_field q 1 y * ε a y := fun q ↦ by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun _ _ ↦
          by ring
      simp_rw [hA1]; rw [Finset.sum_comm]
    have ht2 : (∑ e : Fin A, ∑ f : Fin A, C d e f *
          (A_field e 0 y * (∑ q : Fin A, ∑ a : Fin A, C f q a * A_field q 1 y * ε a y))) =
        ∑ p : Fin A, ∑ q : Fin A, ∑ a : Fin A,
          (∑ e : Fin A, C d p e * C e q a) * A_field p 0 y * A_field q 1 y * ε a y := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [mul_add, Finset.sum_add_distrib, ht1, ht2, ← Finset.sum_add_distrib]
    have hLHS : (∑ p : Fin A, ∑ q : Fin A, ∑ a : Fin A,
          ((∑ e : Fin A, C d e q * C e p a) * A_field p 0 y * A_field q 1 y * ε a y +
            (∑ e : Fin A, C d p e * C e q a) * A_field p 0 y * A_field q 1 y * ε a y)) =
        ∑ p : Fin A, ∑ q : Fin A, ∑ a : Fin A,
          ((∑ e : Fin A, C d e q * C e p a) + (∑ e : Fin A, C d p e * C e q a)) *
            A_field p 0 y * A_field q 1 y * ε a y :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
        Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hLHS]; simp_rw [hjac d, Finset.sum_mul]
    have hRHS : (∑ c : Fin A, ∑ a : Fin A, C d c a *
          (∑ p : Fin A, ∑ q : Fin A, C c p q * A_field p 0 y * A_field q 1 y) * ε a y) =
        ∑ p : Fin A, ∑ q : Fin A, ∑ a : Fin A, ∑ c : Fin A,
          C d c a * C c p q * A_field p 0 y * A_field q 1 y * ε a y := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ a : Fin A, (∑ c : Fin A, ∑ p : Fin A, ∑ q : Fin A,
            C d c a * (C c p q * A_field p 0 y * A_field q 1 y) * ε a y) =
          ∑ p : Fin A, ∑ q : Fin A, ∑ c : Fin A,
            C d c a * C c p q * A_field p 0 y * A_field q 1 y * ε a y := fun a ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
    rw [hRHS]
  have hF_split : (∑ c : Fin A, ∑ a : Fin A,
        C d c a * jetYMFieldStrength C (jetProlongation cfg y) c * ε a y) =
      (∑ c : Fin A, ∑ a : Fin A, C d c a *
        (partialDeriv 0 (A_field c 1) y - partialDeriv 1 (A_field c 0) y) * ε a y) +
      (∑ c : Fin A, ∑ a : Fin A, C d c a *
        (∑ p : Fin A, ∑ q : Fin A, C c p q * A_field p 0 y * A_field q 1 y) * ε a y) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    change _ * (jetProlongation (n := 1) cfg y (gmIdx c 1) 1 (fun _ ↦ 0) -
        jetProlongation (n := 1) cfg y (gmIdx c 0) 1 (fun _ ↦ 1) +
      ∑ p : Fin A, ∑ q : Fin A, C c p q *
        jetProlongation (n := 1) cfg y (gmIdx p 0) 0 Fin.elim0 *
        jetProlongation (n := 1) cfg y (gmIdx q 1) 0 Fin.elim0) * _ = _
    simp_rw [hj_pd, hj_val]; ring
  have hQ_split : (∑ e : Fin A, ∑ f : Fin A, C d e f *
        ((partialDeriv 0 (ε e) y + ∑ c : Fin A, ∑ a : Fin A, C e c a * A_field c 0 y * ε a y) *
          A_field f 1 y +
         A_field e 0 y * (partialDeriv 1 (ε f) y +
          ∑ c : Fin A, ∑ a : Fin A, C f c a * A_field c 1 y * ε a y))) =
      (∑ e : Fin A, ∑ f : Fin A, C d e f *
        (partialDeriv 0 (ε e) y * A_field f 1 y + A_field e 0 y * partialDeriv 1 (ε f) y)) +
      (∑ e : Fin A, ∑ f : Fin A, C d e f *
        ((∑ c : Fin A, ∑ a : Fin A, C e c a * A_field c 0 y * ε a y) * A_field f 1 y +
         A_field e 0 y * (∑ c : Fin A, ∑ a : Fin A, C f c a * A_field c 1 y * ε a y))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, hQ_split, hquad, hF_split]; linarith [hdε]

private theorem lagrangianJetPartial_jetYMFieldStrength {A N_m : ℕ}
    (C : Fin A → Fin A → Fin A → ℝ) (j : JetFiber 2 (A * 2 + N_m) 1) (d b : Fin A)
    (ν μ₁ : Fin 2) :
    fderiv ℝ (jetYMFieldStrength C · d) j (jetUnit (gmIdx b ν) 1 (fun _ ↦ μ₁)) =
      if b = d then (if ν = 1 ∧ μ₁ = 0 then 1 else if ν = 0 ∧ μ₁ = 1 then -1 else 0)
      else 0 := by
  rw [(hasFDerivAt_jetYMFieldStrength C j d).fderiv]
  simp only [jetYMFieldStrengthDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, jetUnit_apply_of_ne_order (n := 1) _ _ (by decide : (0 : Fin 2) ≠ 1),
    zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
  have heval : ∀ (d' : Fin A) (ν' μ' : Fin 2),
      jetUnit (D := 2) (N := A * 2 + N_m) (n := 1) (gmIdx b ν) 1 (fun _ ↦ μ₁)
        (gmIdx d' ν') 1 (fun _ ↦ μ') =
      if b = d' ∧ ν = ν' ∧ μ₁ = μ' then 1 else 0 := fun d' ν' μ' ↦ by
    rw [jetUnit_apply_same_order]
    have hidx : (gmIdx (N_m := N_m) d' ν' = gmIdx b ν) ↔ (b = d' ∧ ν = ν') := by
      simp only [gmIdx, Fin.castAdd_inj, Equiv.apply_eq_iff_eq, Prod.ext_iff, eq_comm]
    have hμ : ((fun _ : Fin ((1 : Fin 2) : ℕ) ↦ μ') = fun _ ↦ μ₁) ↔ μ₁ = μ' :=
      ⟨fun h ↦ (congrFun h ⟨0, by decide⟩).symm, fun h ↦ by subst h; rfl⟩
    rw [if_congr hidx (if_congr hμ rfl rfl) rfl]
    split_ifs <;> simp_all
  rw [heval d 1 0, heval d 0 1]
  fin_cases ν <;> fin_cases μ₁ <;> by_cases hbd : b = d <;> simp [hbd]

private theorem offShell_gauge_invariance_of_fderiv_zero {A N_m : ℕ}
    {L_m : JetFiber 2 (A * 2 + N_m) 1 → ℝ} (hLm : ContDiff ℝ ∞ L_m)
    (C : Fin A → Fin A → Fin A → ℝ)
    (A_field : Fin A → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ_m : Fin N_m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (f_m : SymCoeff 2 N_m A 0) (ε : Fin A → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hA : ∀ b ν, ContDiff ℝ ∞ (A_field b ν)) (hφ : ∀ I, ContDiff ℝ ∞ (φ_m I))
    (hf : ∀ I a k μ, ContDiff ℝ ∞ (f_m I a k μ)) (hε : ∀ a, ContDiff ℝ ∞ (ε a))
    (y : EuclideanSpace ℝ (Fin 2))
    (hδL : fderiv ℝ L_m (jetProlongation (gaugeMatterConfig A_field φ_m) y)
      (jetProlongation (localSymmetryVariation (gaugeMatterSymCoeff 1 C A_field f_m) ε) y) = 0) :
    ∑ K : Fin (A * 2 + N_m),
      eulerLagrangeExpr L_m (gaugeMatterConfig A_field φ_m) K y *
        localSymmetryVariation (gaugeMatterSymCoeff 1 C A_field f_m) ε K y -
      spacetimeDiv (expandedCurrent
        (fullNoetherJetCoeff L_m (gaugeMatterConfig A_field φ_m)
          (gaugeMatterSymCoeff 1 C A_field f_m) 0 0) ε) y = 0 := by
  have hcfg : ∀ K, ContDiff ℝ ∞ (gaugeMatterConfig A_field φ_m K) :=
    contDiff_top_gaugeMatterConfig hA hφ
  have hf_sym := contDiff_top_gaugeMatterSymCoeff (N_m := N_m) 1 C hA hf
  have hδcfg : ∀ K, ContDiff ℝ ∞
      (localSymmetryVariation (gaugeMatterSymCoeff 1 C A_field f_m) ε K) :=
    contDiff_top_localSymmetryVariation hf_sym hε
  have hexp : expandedCurrent (fullNoetherJetCoeff L_m (gaugeMatterConfig A_field φ_m)
      (gaugeMatterSymCoeff 1 C A_field f_m) 0 0) ε =
      boundaryCurrentB L_m (gaugeMatterConfig A_field φ_m)
        (localSymmetryVariation (gaugeMatterSymCoeff 1 C A_field f_m) ε) 0 := by
    ext μ₀ z
    rw [expandedCurrent_fullNoetherJetCoeff hLm hcfg hf_sym 0 0 hε, noetherCurrent_apply]
    have hz : expandedCurrent (D := 2) (A := A) (P := max 1 0 + 0) 0 ε = 0 := by
      ext μ' z'; simp [expandedCurrent_apply]
    rw [hz, Pi.zero_apply, Pi.zero_apply, add_zero]
  rw [hexp]
  have hvar := lagrangian_variation_eq_eulerLagrange_sub_div hLm hcfg hδcfg
    (δx := 0) (fun _ ↦ contDiff_const) y
  have hdiv0 : spacetimeDiv
      (fun μ z ↦ L_m (jetProlongation (gaugeMatterConfig A_field φ_m) z) *
        (0 : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) μ z) y = 0 := by
    simp only [Pi.zero_apply, mul_zero]
    exact spacetimeDiv_zero y
  linarith [hvar, hdiv0, hδL]

/-! ### 2. Counterexample to `A_μ^c` vs `A_ν^c` (`main.tex:288`) -/

private noncomputable def so3StructureConstants (a b c : Fin 3) : ℝ :=
  (Pi.single b (1 : ℝ) ⨯₃ Pi.single c (1 : ℝ)) a

private theorem so3StructureConstants_skew12 (a b c : Fin 3) :
    so3StructureConstants a b c = -so3StructureConstants b a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [so3StructureConstants, cross_apply]

private theorem so3StructureConstants_skew13 (a b c : Fin 3) :
    so3StructureConstants c b a = -so3StructureConstants a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [so3StructureConstants, cross_apply]

private theorem so3StructureConstants_skew23 (a b c : Fin 3) :
    so3StructureConstants a b c = -so3StructureConstants a c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [so3StructureConstants, cross_apply]

private theorem so3StructureConstants_jacobi (d p q a : Fin 3) :
    (∑ e : Fin 3, so3StructureConstants d e q * so3StructureConstants e p a) +
      (∑ e : Fin 3, so3StructureConstants d p e * so3StructureConstants e q a) =
      ∑ c : Fin 3, so3StructureConstants d c a * so3StructureConstants c p q := by
  let instLR : LieRing (Fin 3 → ℝ) := Cross.lieRing
  let instLieAlg : @LieAlgebra ℝ (Fin 3 → ℝ) _ instLR :=
    { toModule := Pi.module _ _ ℝ
      lie_smul := fun t u v ↦ LinearMap.map_smul (crossProduct u) t v }
  have hC : ∀ x y z : Fin 3,
      @lieStructureConstants 3 (Fin 3 → ℝ) instLR instLieAlg (Pi.basisFun ℝ (Fin 3)) x y z =
        so3StructureConstants x y z := fun x y z ↦ by
    change (Pi.basisFun ℝ (Fin 3)).repr
      (Pi.basisFun ℝ (Fin 3) y ⨯₃ Pi.basisFun ℝ (Fin 3) z) x = _
    simp [Pi.basisFun_apply, Pi.basisFun_repr, so3StructureConstants]
  simpa only [hC] using @jacobi_lieStructureConstants 3 (Fin 3 → ℝ) instLR instLieAlg
    (Pi.basisFun ℝ (Fin 3)) d p q a

private noncomputable def ym2DLagrangian (j : JetFiber 2 (3 * 2 + 0) 1) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : Fin 3, (jetYMFieldStrength so3StructureConstants j d) ^ 2

private theorem contDiff_top_ym2DLagrangian : ContDiff ℝ ∞ ym2DLagrangian :=
  contDiff_const.mul <| ContDiff.sum fun d _ ↦
    (contDiff_top_jetYMFieldStrength so3StructureConstants d).pow 2

private theorem fderiv_ym2DLagrangian_apply (j v : JetFiber 2 (3 * 2 + 0) 1) :
    fderiv ℝ ym2DLagrangian j v = ∑ d : Fin 3,
      jetYMFieldStrength so3StructureConstants j d *
        jetYMFieldStrengthDeriv so3StructureConstants j d v := by
  have hf : HasFDerivAt ym2DLagrangian (∑ d : Fin 3,
      jetYMFieldStrength so3StructureConstants j d •
        jetYMFieldStrengthDeriv so3StructureConstants j d) j := by
    have hsum : HasFDerivAt (fun w ↦ ∑ d : Fin 3,
        (jetYMFieldStrength so3StructureConstants w d) ^ 2)
        (∑ d : Fin 3, (2 * jetYMFieldStrength so3StructureConstants j d) •
          jetYMFieldStrengthDeriv so3StructureConstants j d) j :=
      HasFDerivAt.fun_sum fun d _ ↦ by
        have hF := hasFDerivAt_jetYMFieldStrength (N_m := 0) so3StructureConstants j d
        refine ((hF.mul hF).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by dsimp; rw [pow_two])).congr_fderiv ?_
        ext w; simp [two_mul, add_smul, smul_eq_mul]
    refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext w
    simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hf.fderiv]; simp

private theorem lagrangianJetPartial_ym2DLagrangian (j : JetFiber 2 (3 * 2 + 0) 1)
    (b : Fin 3) (ν μ₁ : Fin 2) :
    lagrangianJetPartial ym2DLagrangian (gmIdx b ν) 1 (fun _ ↦ μ₁) j =
      if ν = 1 ∧ μ₁ = 0 then jetYMFieldStrength so3StructureConstants j b
      else if ν = 0 ∧ μ₁ = 1 then -jetYMFieldStrength so3StructureConstants j b
      else 0 := by
  rw [lagrangianJetPartial_apply,
    symmetrizeTensor_eq_self (fun σ α ↦ congrArg _ (funext fun i ↦ congrArg α (Fin.ext (by
      have h1 := (σ i).2; have h2 := i.2; change _ < ((1 : Fin 2) : ℕ) at h1 h2; omega)))),
    fderiv_ym2DLagrangian_apply]
  have heach : ∀ d : Fin 3,
      jetYMFieldStrengthDeriv so3StructureConstants j d
        (jetUnit (gmIdx b ν) 1 (fun _ ↦ μ₁)) =
      if b = d then (if ν = 1 ∧ μ₁ = 0 then 1 else if ν = 0 ∧ μ₁ = 1 then -1 else 0)
      else 0 := fun d ↦ by
    rw [← (hasFDerivAt_jetYMFieldStrength so3StructureConstants j d).fderiv]
    exact lagrangianJetPartial_jetYMFieldStrength so3StructureConstants j d b ν μ₁
  simp_rw [heach]
  rw [Finset.sum_eq_single b (fun d _ hd ↦ by simp [hd.symm])
    (fun h ↦ absurd (Finset.mem_univ b) h)]
  fin_cases ν <;> fin_cases μ₁ <;> simp

private def so3WitnessA (b : Fin 3) (ν : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if b = 1 ∧ ν = 1 then y 0
  else if b = 2 ∧ ν = 0 then 1
  else if b = 2 ∧ ν = 1 then 2
  else 0

private theorem contDiff_top_so3WitnessA (b : Fin 3) (ν : Fin 2) :
    ContDiff ℝ ∞ (so3WitnessA b ν) := by
  by_cases h1 : b = 1 ∧ ν = 1
  · have hfn : so3WitnessA b ν = fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) y := by
      ext y; simp [so3WitnessA, h1]
    rw [hfn]; exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  · by_cases h2 : b = 2 ∧ ν = 0
    · have hfn : so3WitnessA b ν = fun _ ↦ 1 := by ext y; simp [so3WitnessA, h2]
      rw [hfn]; exact contDiff_const
    · by_cases h3 : b = 2 ∧ ν = 1
      · have hfn : so3WitnessA b ν = fun _ ↦ 2 := by ext y; simp [so3WitnessA, h3]
        rw [hfn]; exact contDiff_const
      · have hfn : so3WitnessA b ν = fun _ ↦ 0 := by ext y; simp [so3WitnessA, h1, h2, h3]
        rw [hfn]; exact contDiff_const

private theorem partialDeriv_so3WitnessA (b : Fin 3) (ν μ : Fin 2) :
    partialDeriv μ (so3WitnessA b ν) 0 = if b = 1 ∧ ν = 1 ∧ μ = 0 then 1 else 0 := by
  by_cases h1 : b = 1 ∧ ν = 1
  · have hfn : so3WitnessA b ν = fun y ↦ y 0 := by ext y; simp [so3WitnessA, h1]
    rw [hfn, partialDeriv_coord]; fin_cases μ <;> simp [h1]
  · have hconst : ∃ c : ℝ, so3WitnessA b ν = fun _ ↦ c := by
      by_cases h2 : b = 2 ∧ ν = 0
      · exact ⟨1, by ext y; simp [so3WitnessA, h2]⟩
      · by_cases h3 : b = 2 ∧ ν = 1
        · exact ⟨2, by ext y; simp [so3WitnessA, h3]⟩
        · exact ⟨0, by ext y; simp [so3WitnessA, h1, h2, h3]⟩
    rcases hconst with ⟨c, hc⟩
    have hnot : ¬(b = 1 ∧ ν = 1 ∧ μ = 0) := fun ⟨hb, hν, _⟩ ↦ h1 ⟨hb, hν⟩
    rw [hc, partialDeriv_const]; simp [hnot]

private theorem so3Witness_jetYMFieldStrength (d : Fin 3) :
    jetYMFieldStrength so3StructureConstants
        (jetProlongation (gaugeMatterConfig so3WitnessA Fin.elim0) 0) d =
      if d = 1 then 1 else 0 := by
  have hp : ∀ b ν μ, jetProlongation (n := 1) (gaugeMatterConfig so3WitnessA Fin.elim0) 0
      (gmIdx b ν) 1 (fun _ ↦ μ) = if b = 1 ∧ ν = 1 ∧ μ = 0 then 1 else 0 := fun b ν μ ↦ by
    change iteratedPartial (fun _ : Fin 1 ↦ μ)
      (gaugeMatterConfig so3WitnessA Fin.elim0 (Fin.castAdd 0 (finProdFinEquiv (b, ν)))) 0 = _
    rw [iteratedPartial_one, gaugeMatterConfig_gauge, partialDeriv_so3WitnessA]
  have hv : ∀ b ν, jetProlongation (n := 1) (gaugeMatterConfig so3WitnessA Fin.elim0) 0
      (gmIdx b ν) 0 Fin.elim0 = so3WitnessA b ν 0 := fun b ν ↦ by
    change iteratedPartial Fin.elim0
      (gaugeMatterConfig so3WitnessA Fin.elim0 (Fin.castAdd 0 (finProdFinEquiv (b, ν)))) 0 = _
    rw [iteratedPartial_zero_order]
    exact congrFun (gaugeMatterConfig_gauge so3WitnessA Fin.elim0 b ν) 0
  change jetProlongation (n := 1) (gaugeMatterConfig so3WitnessA Fin.elim0) 0
      (gmIdx d 1) 1 (fun _ ↦ 0) -
    jetProlongation (n := 1) (gaugeMatterConfig so3WitnessA Fin.elim0) 0
      (gmIdx d 0) 1 (fun _ ↦ 1) +
    ∑ e : Fin 3, ∑ f : Fin 3, so3StructureConstants d e f *
      jetProlongation (n := 1) (gaugeMatterConfig so3WitnessA Fin.elim0) 0
        (gmIdx e 0) 0 Fin.elim0 *
      jetProlongation (n := 1) (gaugeMatterConfig so3WitnessA Fin.elim0) 0
        (gmIdx f 1) 0 Fin.elim0 = _
  rw [hp d 1 0, hp d 0 1]; simp_rw [hv]
  fin_cases d <;> simp [so3WitnessA, so3StructureConstants, cross_apply, Fin.sum_univ_three]

private theorem sum_fin1_bvert_eval {D : ℕ}
    (F : ∀ k : Fin (0 + 1 + 1), (Fin k.1 → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (G : EuclideanSpace ℝ (Fin D) → ℝ) (μ₁ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    (∑ j : Fin (0 + 1), ∑ i : Fin (j.1 + 1),
      (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
        ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
          iteratedPartial β (fun y ↦
            F ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
              ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega)) y *
            iteratedPartial γ G y) x) =
      -(F 1 (fun _ ↦ μ₁) x * G x) := by
  have hj0 : ∀ j : Fin (0 + 1), j = 0 := fun j ↦ Fin.ext (by omega)
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ absurd (hj0 j) hj)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hi0 : ∀ i : Fin ((0 : Fin (0 + 1)).1 + 1), i = 0 := fun i ↦
    Fin.ext (by have := i.2; omega)
  rw [Finset.sum_eq_single 0 (fun i _ hi ↦ absurd (hi0 i) hi)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hzβ : (0 : Fin ((0 : Fin (0 + 1)).1 + 1)).1 = 0 := rfl
  have hγ_fin : (⟨(0 : Fin (0 + 1)).1 - (0 : Fin ((0 : Fin (0 + 1)).1 + 1)).1,
      by omega⟩ : Fin 1).1 = 0 := rfl
  have hβ0 : ∀ β : Fin (0 : Fin ((0 : Fin (0 + 1)).1 + 1)).1 → Fin D,
      β = Fin.elim0 ∘ finCongr hzβ := fun β ↦ funext fun t ↦ absurd t.2 (by omega)
  have hγ0 : ∀ γ : Fin ((0 : Fin (0 + 1)).1 - (0 : Fin ((0 : Fin (0 + 1)).1 + 1)).1) → Fin D,
      γ = Fin.elim0 ∘ finCongr hγ_fin := fun γ ↦ funext fun t ↦ absurd t.2 (by omega)
  rw [Finset.sum_eq_single (Fin.elim0 ∘ finCongr hzβ) (fun β _ h ↦ absurd (hβ0 β) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single (Fin.elim0 ∘ finCongr hγ_fin) (fun γ _ h ↦ absurd (hγ0 γ) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hβ_it : ∀ H : EuclideanSpace ℝ (Fin D) → ℝ,
      iteratedPartial (Fin.elim0 ∘ finCongr hzβ) H x = H x := fun H ↦
    iteratedPartial_of_val_zero hzβ H x
  have hγ_it : ∀ y, iteratedPartial (Fin.elim0 ∘ finCongr hγ_fin) G y = G y := fun y ↦
    iteratedPartial_of_val_zero hγ_fin G y
  rw [hβ_it]; simp_rw [hγ_it]
  have harg : ∀ h, F ⟨(0 : Fin (0 + 1)).1 + 1, Nat.succ_lt_succ (0 : Fin (0 + 1)).2⟩
      ((Fin.cons μ₁ (Fin.append (Fin.elim0 ∘ finCongr hzβ)
        (Fin.elim0 ∘ finCongr hγ_fin))) ∘ finCongr h) x = F 1 (fun _ ↦ μ₁) x := fun h ↦ by
    change F 1 _ x = F 1 _ x
    refine congrArg (fun α ↦ F 1 α x) (funext fun k ↦ ?_)
    have h0 : finCongr h k = 0 := Fin.ext (by have := k.2; omega)
    rw [Function.comp_apply, h0, Fin.cons_zero]
  rw [harg]
  simp

private theorem so3Witness_j0_eq (μ₁ : Fin 2) :
    fullNoetherJetCoeff ym2DLagrangian (gaugeMatterConfig so3WitnessA Fin.elim0)
      (gaugeMatterSymCoeff 1 so3StructureConstants so3WitnessA (Fin.elim0 : SymCoeff 2 0 3 0))
      0 0 0 0 (fun _ ↦ μ₁) 0 = if μ₁ = 0 then -2 else 1 := by
  let f0 : SymCoeff 2 0 3 0 := Fin.elim0
  have hk0 : (0 : CurrentCoeff 2 3 (max 1 0 + 0)) 0 0 (fun _ ↦ μ₁) 0 = 0 := rfl
  rw [gauge_lowest_order_current_eq 1 so3StructureConstants contDiff_top_ym2DLagrangian
    contDiff_top_so3WitnessA (fun I ↦ Fin.elim0 I) f0 0 0 μ₁ 0,
    Fin.sum_univ_zero, hk0, add_zero, add_zero]
  have hj1 : ∀ (b c : Fin 3) (ν : Fin 2),
      (∑ j : Fin 1, ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin 2, ∑ γ : Fin (j.1 - i.1) → Fin 2,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial ym2DLagrangian (Fin.castAdd 0 (finProdFinEquiv (b, ν)))
                ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation (gaugeMatterConfig so3WitnessA Fin.elim0) y) *
              iteratedPartial γ (so3WitnessA c ν) y) 0) =
      -(lagrangianJetPartial ym2DLagrangian (gmIdx b ν) 1 (fun _ ↦ μ₁)
          (jetProlongation (gaugeMatterConfig so3WitnessA Fin.elim0) 0) *
        so3WitnessA c ν 0) := fun b c ν ↦
    sum_fin1_bvert_eval (fun k μ y ↦ lagrangianJetPartial ym2DLagrangian
      (Fin.castAdd 0 (finProdFinEquiv (b, ν))) k μ
      (jetProlongation (gaugeMatterConfig so3WitnessA Fin.elim0) y)) (so3WitnessA c ν) μ₁ 0
  simp_rw [hj1, lagrangianJetPartial_ym2DLagrangian, so3Witness_jetYMFieldStrength]
  fin_cases μ₁ <;>
    simp [Fin.sum_univ_three, so3StructureConstants, cross_apply, so3WitnessA]

/-- **Source Erratum Counterexample (`main.tex:288`, `A_\mu^c` vs `A_\nu^c`)**:
on the smooth `C^∞` `2D` `𝔰𝔬(3)` Yang–Mills theory (`D = 2, A = 3, N_m = 0, n = 1, m = 0`), local
gauge invariance holds identically off-shell for all smooth gauge fields `A'` and gauge parameters
`ε` (`K = 0`), yet at `x = 0` along `so3WitnessA` the true lowest-order coefficients `j_0^0(0) = -2`
and `j_0^1(0) = 1` differ from every reading of the uncontracted `A_\mu^c` index printed in Eq.
`\eqref{labo1}` (`main.tex:288`). -/
theorem erratum_eq288_counterexample :
    ∃ (C : Fin 3 → Fin 3 → Fin 3 → ℝ)
      (L_m : JetFiber 2 (3 * 2 + 0) 1 → ℝ)
      (A_field : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ a b c, C a b c = -C a c b) ∧
      (∀ a b c, C c b a = -C a b c) ∧
      C 0 1 2 = 1 ∧
      ContDiff ℝ ∞ L_m ∧
      (∀ b ν, ContDiff ℝ ∞ (A_field b ν)) ∧
      (∀ (A' : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
        (ε : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ b ν, ContDiff ℝ ∞ (A' b ν)) → (∀ a, ContDiff ℝ ∞ (ε a)) →
        ∀ y,
          ∑ K : Fin (3 * 2 + 0),
            eulerLagrangeExpr L_m (gaugeMatterConfig A' Fin.elim0) K y *
              localSymmetryVariation (gaugeMatterSymCoeff 1 C A' (Fin.elim0 : SymCoeff 2 0 3 0))
                ε K y -
            spacetimeDiv (expandedCurrent
              (fullNoetherJetCoeff L_m (gaugeMatterConfig A' Fin.elim0)
                (gaugeMatterSymCoeff 1 C A' (Fin.elim0 : SymCoeff 2 0 3 0)) 0 0) ε) y = 0) ∧
      fullNoetherJetCoeff L_m (gaugeMatterConfig A_field Fin.elim0)
        (gaugeMatterSymCoeff 1 C A_field (Fin.elim0 : SymCoeff 2 0 3 0)) 0 0
        0 0 (fun _ ↦ 0) 0 = -2 ∧
      fullNoetherJetCoeff L_m (gaugeMatterConfig A_field Fin.elim0)
        (gaugeMatterSymCoeff 1 C A_field (Fin.elim0 : SymCoeff 2 0 3 0)) 0 0
        0 0 (fun _ ↦ 1) 0 = 1 ∧
      (∀ μ : Fin 2, ∃ μ₁ : Fin 2,
        fullNoetherJetCoeff L_m (gaugeMatterConfig A_field Fin.elim0)
          (gaugeMatterSymCoeff 1 C A_field (Fin.elim0 : SymCoeff 2 0 3 0)) 0 0
          0 0 (fun _ ↦ μ₁) 0 ≠
          1 * ∑ b : Fin 3, ∑ c : Fin 3, C 0 b c * ∑ ν : Fin 2,
            (-1 : ℝ) * lagrangianJetPartial L_m (Fin.castAdd 0 (finProdFinEquiv (b, ν))) 1
              (fun _ ↦ μ₁) (jetProlongation (gaugeMatterConfig A_field Fin.elim0) 0) *
            A_field c μ 0) ∧
      (fullNoetherJetCoeff L_m (gaugeMatterConfig A_field Fin.elim0)
          (gaugeMatterSymCoeff 1 C A_field (Fin.elim0 : SymCoeff 2 0 3 0)) 0 0
          0 0 (fun _ ↦ 0) 0 ≠
        ∑ μ : Fin 2, 1 * ∑ b : Fin 3, ∑ c : Fin 3, C 0 b c * ∑ ν : Fin 2,
          (-1 : ℝ) * lagrangianJetPartial L_m (Fin.castAdd 0 (finProdFinEquiv (b, ν))) 1
            (fun _ ↦ 0) (jetProlongation (gaugeMatterConfig A_field Fin.elim0) 0) *
          A_field c μ 0) := by
  let f0 : SymCoeff 2 0 3 0 := Fin.elim0
  refine ⟨so3StructureConstants, ym2DLagrangian, so3WitnessA, so3StructureConstants_skew23,
    so3StructureConstants_skew13, by simp [so3StructureConstants, cross_apply],
    contDiff_top_ym2DLagrangian, contDiff_top_so3WitnessA, ?_,
    so3Witness_j0_eq 0, so3Witness_j0_eq 1, ?_, ?_⟩
  · intro A' ε hA' hε y
    refine offShell_gauge_invariance_of_fderiv_zero contDiff_top_ym2DLagrangian
      so3StructureConstants A' Fin.elim0 f0 ε hA' (fun I ↦ Fin.elim0 I)
      (fun I ↦ Fin.elim0 I) hε y ?_
    rw [fderiv_ym2DLagrangian_apply]
    have hvarF : ∀ d : Fin 3,
        jetYMFieldStrengthDeriv so3StructureConstants
          (jetProlongation (gaugeMatterConfig A' Fin.elim0) y) d
          (jetProlongation (localSymmetryVariation
            (gaugeMatterSymCoeff 1 so3StructureConstants A' f0) ε) y) =
        ∑ c : Fin 3, ∑ a : Fin 3, so3StructureConstants d c a *
          jetYMFieldStrength so3StructureConstants
            (jetProlongation (gaugeMatterConfig A' Fin.elim0) y) c * ε a y := fun d ↦
      jetYMFieldStrength_gauge_variation so3StructureConstants so3StructureConstants_skew23
        so3StructureConstants_jacobi hA' hε d y
    simp_rw [hvarF, Finset.mul_sum]
    have hswap : (∑ d : Fin 3, ∑ c : Fin 3, ∑ a : Fin 3,
          jetYMFieldStrength so3StructureConstants
            (jetProlongation (gaugeMatterConfig A' Fin.elim0) y) d *
          (so3StructureConstants d c a * jetYMFieldStrength so3StructureConstants
            (jetProlongation (gaugeMatterConfig A' Fin.elim0) y) c * ε a y)) =
        ∑ a : Fin 3, ∑ d : Fin 3, ∑ c : Fin 3,
          jetYMFieldStrength so3StructureConstants
            (jetProlongation (gaugeMatterConfig A' Fin.elim0) y) d *
          (so3StructureConstants d c a * jetYMFieldStrength so3StructureConstants
            (jetProlongation (gaugeMatterConfig A' Fin.elim0) y) c * ε a y) :=
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hswap]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hskew : (∑ d : Fin 3, ∑ c : Fin 3,
          jetYMFieldStrength so3StructureConstants
            (jetProlongation (gaugeMatterConfig A' Fin.elim0) y) d *
          (so3StructureConstants d c a * jetYMFieldStrength so3StructureConstants
            (jetProlongation (gaugeMatterConfig A' Fin.elim0) y) c * ε a y)) =
        -(∑ d : Fin 3, ∑ c : Fin 3,
          jetYMFieldStrength so3StructureConstants
            (jetProlongation (gaugeMatterConfig A' Fin.elim0) y) d *
          (so3StructureConstants d c a * jetYMFieldStrength so3StructureConstants
            (jetProlongation (gaugeMatterConfig A' Fin.elim0) y) c * ε a y)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [so3StructureConstants_skew12 d c a]; ring
    linarith
  · have hpr : ∀ μ₁ μ' : Fin 2,
        1 * ∑ b : Fin 3, ∑ c : Fin 3, so3StructureConstants 0 b c * ∑ ν : Fin 2,
          (-1 : ℝ) * lagrangianJetPartial ym2DLagrangian
            (Fin.castAdd 0 (finProdFinEquiv (b, ν))) 1 (fun _ ↦ μ₁)
            (jetProlongation (gaugeMatterConfig so3WitnessA Fin.elim0) 0) *
          so3WitnessA c μ' 0 =
        if μ₁ = 0 then -so3WitnessA 2 μ' 0 else so3WitnessA 2 μ' 0 := fun μ₁ μ' ↦ by
      have hlp : ∀ b ν, lagrangianJetPartial ym2DLagrangian
          (Fin.castAdd 0 (finProdFinEquiv (b, ν))) 1 (fun _ ↦ μ₁)
          (jetProlongation (gaugeMatterConfig so3WitnessA Fin.elim0) 0) =
          if b = 1 then (if ν = 1 ∧ μ₁ = 0 then 1 else if ν = 0 ∧ μ₁ = 1 then -1 else 0)
          else 0 := fun b ν ↦ by
        change lagrangianJetPartial ym2DLagrangian (gmIdx b ν) 1 (fun _ ↦ μ₁) _ = _
        rw [lagrangianJetPartial_ym2DLagrangian, so3Witness_jetYMFieldStrength b]
        fin_cases b <;> simp
      simp_rw [hlp]
      fin_cases μ₁ <;> simp [Fin.sum_univ_three, so3StructureConstants, cross_apply]
    intro μ
    fin_cases μ
    · refine ⟨0, ?_⟩
      change _ ≠ 1 * ∑ b : Fin 3, ∑ c : Fin 3, _ * ∑ ν : Fin 2, _ * so3WitnessA c 0 0
      rw [so3Witness_j0_eq 0, hpr 0 0]; simp [so3WitnessA]
    · refine ⟨1, ?_⟩
      change _ ≠ 1 * ∑ b : Fin 3, ∑ c : Fin 3, _ * ∑ ν : Fin 2, _ * so3WitnessA c 1 0
      rw [so3Witness_j0_eq 1, hpr 1 1]; simp [so3WitnessA]
  · have hpr : ∀ μ' : Fin 2,
        1 * ∑ b : Fin 3, ∑ c : Fin 3, so3StructureConstants 0 b c * ∑ ν : Fin 2,
          (-1 : ℝ) * lagrangianJetPartial ym2DLagrangian
            (Fin.castAdd 0 (finProdFinEquiv (b, ν))) 1 (fun _ ↦ 0)
            (jetProlongation (gaugeMatterConfig so3WitnessA Fin.elim0) 0) *
          so3WitnessA c μ' 0 = -so3WitnessA 2 μ' 0 := fun μ' ↦ by
      have hlp : ∀ b ν, lagrangianJetPartial ym2DLagrangian
          (Fin.castAdd 0 (finProdFinEquiv (b, ν))) 1 (fun _ ↦ 0)
          (jetProlongation (gaugeMatterConfig so3WitnessA Fin.elim0) 0) =
          if b = 1 then (if ν = 1 then 1 else 0) else 0 := fun b ν ↦ by
        change lagrangianJetPartial ym2DLagrangian (gmIdx b ν) 1 (fun _ ↦ 0) _ = _
        rw [lagrangianJetPartial_ym2DLagrangian, so3Witness_jetYMFieldStrength b]
        fin_cases b <;> simp
      simp_rw [hlp]
      simp [Fin.sum_univ_three, so3StructureConstants, cross_apply]
    rw [so3Witness_j0_eq 0, Fin.sum_univ_two, hpr 0, hpr 1]
    simp [so3WitnessA]

/-! ### 3. Counterexample to `C^{abc}` vs `C^{bca}` (`main.tex:288`) -/

private def aff1StructureConstants (a b c : Fin 2) : ℝ :=
  if a = 0 then (if b = 0 ∧ c = 1 then 1 else if b = 1 ∧ c = 0 then -1 else 0) else 0

private theorem aff1StructureConstants_skew23 (a b c : Fin 2) :
    aff1StructureConstants a b c = -aff1StructureConstants a c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [aff1StructureConstants]

private theorem aff1StructureConstants_jacobi (d p q a : Fin 2) :
    (∑ e : Fin 2, aff1StructureConstants d e q * aff1StructureConstants e p a) +
      (∑ e : Fin 2, aff1StructureConstants d p e * aff1StructureConstants e q a) =
      ∑ c : Fin 2, aff1StructureConstants d c a * aff1StructureConstants c p q := by
  let instLR : LieRing (Fin 2 → ℝ) :=
    { Pi.addCommGroup with
      bracket := fun u v i ↦ if i = 0 then u 0 * v 1 - u 1 * v 0 else 0
      add_lie := fun x y z ↦ by
        ext i
        change (if i = 0 then (x 0 + y 0) * z 1 - (x 1 + y 1) * z 0 else 0) =
          (if i = 0 then x 0 * z 1 - x 1 * z 0 else 0) +
            (if i = 0 then y 0 * z 1 - y 1 * z 0 else 0)
        fin_cases i
        · simp; ring
        · simp
      lie_add := fun x y z ↦ by
        ext i
        change (if i = 0 then x 0 * (y 1 + z 1) - x 1 * (y 0 + z 0) else 0) =
          (if i = 0 then x 0 * y 1 - x 1 * y 0 else 0) +
            (if i = 0 then x 0 * z 1 - x 1 * z 0 else 0)
        fin_cases i
        · simp; ring
        · simp
      lie_self := fun x ↦ by
        ext i; change (if i = 0 then x 0 * x 1 - x 1 * x 0 else 0) = 0
        fin_cases i
        · simp; ring
        · simp
      leibniz_lie := fun x y z ↦ by
        ext i
        change (if i = 0 then
            x 0 * (if (1 : Fin 2) = 0 then y 0 * z 1 - y 1 * z 0 else 0) -
            x 1 * (if (0 : Fin 2) = 0 then y 0 * z 1 - y 1 * z 0 else 0) else 0) =
          (if i = 0 then (if (0 : Fin 2) = 0 then x 0 * y 1 - x 1 * y 0 else 0) * z 1 -
            (if (1 : Fin 2) = 0 then x 0 * y 1 - x 1 * y 0 else 0) * z 0 else 0) +
          (if i = 0 then y 0 * (if (1 : Fin 2) = 0 then x 0 * z 1 - x 1 * z 0 else 0) -
            y 1 * (if (0 : Fin 2) = 0 then x 0 * z 1 - x 1 * z 0 else 0) else 0)
        fin_cases i
        · simp; ring
        · simp }
  let instLieAlg : @LieAlgebra ℝ (Fin 2 → ℝ) _ instLR :=
    { toModule := Pi.module _ _ ℝ
      lie_smul := fun t u v ↦ by
        ext i
        change (if i = 0 then u 0 * (t * v 1) - u 1 * (t * v 0) else 0) =
          t * (if i = 0 then u 0 * v 1 - u 1 * v 0 else 0)
        fin_cases i
        · simp; ring
        · simp }
  have hC : ∀ x y z : Fin 2,
      @lieStructureConstants 2 (Fin 2 → ℝ) instLR instLieAlg (Pi.basisFun ℝ (Fin 2)) x y z =
        aff1StructureConstants x y z := fun x y z ↦ by
    change (Pi.basisFun ℝ (Fin 2)).repr
      (@Bracket.bracket _ _ instLR.toBracket
        (Pi.basisFun ℝ (Fin 2) y) (Pi.basisFun ℝ (Fin 2) z)) x = _
    simp only [Pi.basisFun_repr, Pi.basisFun_apply]
    change (if x = 0 then
      (Pi.single y (1 : ℝ) : Fin 2 → ℝ) 0 * (Pi.single z (1 : ℝ) : Fin 2 → ℝ) 1 -
        (Pi.single y (1 : ℝ) : Fin 2 → ℝ) 1 * (Pi.single z (1 : ℝ) : Fin 2 → ℝ) 0 else 0) = _
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [aff1StructureConstants]
  simpa only [hC] using @jacobi_lieStructureConstants 2 (Fin 2 → ℝ) instLR instLieAlg
    (Pi.basisFun ℝ (Fin 2)) d p q a

private noncomputable def bf2DLagrangian (j : JetFiber 2 (2 * 2 + 2) 1) : ℝ :=
  ∑ d : Fin 2, j (Fin.natAdd 4 d) 0 Fin.elim0 *
    jetYMFieldStrength aff1StructureConstants j d

private theorem contDiff_top_bf2DLagrangian : ContDiff ℝ ∞ bf2DLagrangian := by
  refine ContDiff.sum fun d _ ↦ ?_
  exact (jetProjCLM 2 2 (Fin.natAdd 4 d) 0 Fin.elim0).contDiff.mul
    (contDiff_top_jetYMFieldStrength aff1StructureConstants d)

private noncomputable def bf2DLagrangianDeriv (j : JetFiber 2 (2 * 2 + 2) 1) :
    JetFiber 2 (2 * 2 + 2) 1 →L[ℝ] ℝ :=
  ∑ d : Fin 2,
    (jetYMFieldStrength aff1StructureConstants j d • jetProjCLM 2 2 (Fin.natAdd 4 d) 0 Fin.elim0 +
      j (Fin.natAdd 4 d) 0 Fin.elim0 • jetYMFieldStrengthDeriv aff1StructureConstants j d)

private theorem hasFDerivAt_bf2DLagrangian (j : JetFiber 2 (2 * 2 + 2) 1) :
    HasFDerivAt bf2DLagrangian (bf2DLagrangianDeriv j) j := by
  refine HasFDerivAt.fun_sum fun d _ ↦ ?_
  have h1 := (jetProjCLM 2 2 (Fin.natAdd 4 d) 0 Fin.elim0).hasFDerivAt (x := j)
  have h2 := hasFDerivAt_jetYMFieldStrength (N_m := 2) aff1StructureConstants j d
  refine (h1.mul h2).congr_fderiv ?_
  ext v; simp [jetProjCLM, add_comm]

private theorem lagrangianJetPartial_bf2DLagrangian_gauge (j : JetFiber 2 (2 * 2 + 2) 1)
    (b ν μ₁ : Fin 2) :
    lagrangianJetPartial bf2DLagrangian (gmIdx b ν) 1 (fun _ ↦ μ₁) j =
      if ν = 1 ∧ μ₁ = 0 then j (Fin.natAdd 4 b) 0 Fin.elim0
      else if ν = 0 ∧ μ₁ = 1 then -j (Fin.natAdd 4 b) 0 Fin.elim0
      else 0 := by
  rw [lagrangianJetPartial_apply,
    symmetrizeTensor_eq_self (fun σ α ↦ congrArg _ (funext fun i ↦ congrArg α (Fin.ext (by
      have h1 := (σ i).2; have h2 := i.2; change _ < ((1 : Fin 2) : ℕ) at h1 h2; omega)))),
    (hasFDerivAt_bf2DLagrangian j).fderiv]
  simp only [bf2DLagrangianDeriv, sum_apply, add_apply, smul_apply, smul_eq_mul]
  have hzero : ∀ d : Fin 2,
      jetProjCLM 2 2 (Fin.natAdd 4 d) 0 Fin.elim0 (jetUnit (gmIdx b ν) 1 (fun _ ↦ μ₁)) = 0 :=
    fun d ↦ by
      change jetUnit (gmIdx b ν) 1 (fun _ ↦ μ₁) (Fin.natAdd 4 d) 0 Fin.elim0 = 0
      exact jetUnit_apply_of_ne_order _ _ (by decide : (0 : Fin 2) ≠ 1) _ _
  have heach : ∀ d : Fin 2,
      jetYMFieldStrengthDeriv aff1StructureConstants j d
        (jetUnit (gmIdx b ν) 1 (fun _ ↦ μ₁)) =
      if b = d then (if ν = 1 ∧ μ₁ = 0 then 1 else if ν = 0 ∧ μ₁ = 1 then -1 else 0)
      else 0 := fun d ↦ by
    rw [← (hasFDerivAt_jetYMFieldStrength aff1StructureConstants j d).fderiv]
    exact lagrangianJetPartial_jetYMFieldStrength aff1StructureConstants j d b ν μ₁
  simp_rw [hzero, mul_zero, zero_add, heach]
  rw [Finset.sum_eq_single b (fun d _ hd ↦ by simp [hd.symm])
    (fun h ↦ absurd (Finset.mem_univ b) h)]
  fin_cases ν <;> fin_cases μ₁ <;> simp

private theorem lagrangianJetPartial_bf2DLagrangian_matter (j : JetFiber 2 (2 * 2 + 2) 1)
    (I μ₁ : Fin 2) :
    lagrangianJetPartial bf2DLagrangian (Fin.natAdd 4 I) 1 (fun _ ↦ μ₁) j = 0 := by
  rw [lagrangianJetPartial_apply,
    symmetrizeTensor_eq_self (fun σ α ↦ congrArg _ (funext fun i ↦ congrArg α (Fin.ext (by
      have h1 := (σ i).2; have h2 := i.2; change _ < ((1 : Fin 2) : ℕ) at h1 h2; omega)))),
    (hasFDerivAt_bf2DLagrangian j).fderiv]
  simp only [bf2DLagrangianDeriv, sum_apply, add_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  have h1 : jetProjCLM 2 2 (Fin.natAdd 4 d) 0 Fin.elim0
      (jetUnit (D := 2) (N := 2 * 2 + 2) (n := 1) (Fin.natAdd 4 I) 1 (fun _ ↦ μ₁)) = 0 := by
    change jetUnit (Fin.natAdd 4 I) 1 (fun _ ↦ μ₁) (Fin.natAdd 4 d) 0 Fin.elim0 = 0
    exact jetUnit_apply_of_ne_order _ _ (by decide : (0 : Fin 2) ≠ 1) _ _
  have h2 : jetYMFieldStrengthDeriv aff1StructureConstants j d
      (jetUnit (D := 2) (N := 2 * 2 + 2) (n := 1) (Fin.natAdd 4 I) 1 (fun _ ↦ μ₁)) = 0 := by
    have hne : ∀ (b ν : Fin 2), gmIdx (N_m := 2) b ν ≠ Fin.natAdd 4 I := fun b ν h ↦ by
      have hv := congrArg Fin.val h
      simp only [gmIdx, Fin.val_castAdd, Fin.val_natAdd] at hv
      have hlt := (finProdFinEquiv (b, ν)).2; omega
    simp only [jetYMFieldStrengthDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, jetUnit_apply_of_ne_field (hne _ _), sub_self, mul_zero, zero_mul, add_zero,
      Finset.sum_const_zero]
  rw [h1, h2, mul_zero, mul_zero, add_zero]

private def bfMatterSymCoeff (χ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) :
    SymCoeff 2 2 2 0 :=
  fun I a _ _ y ↦ -∑ e : Fin 2, aff1StructureConstants e I a * χ e y

private def aff1WitnessA (b _ : Fin 2) (_ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if b = 0 then 1 else 0

private def aff1WitnessChi (I : Fin 2) (_ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if I = 0 then 1 else 0

/-- **Source Erratum Counterexample (`main.tex:288`, `C^{abc}` vs `C^{bca}`)**:
on the smooth `C^∞` `2D` `aff(1)` non-abelian BF gauge theory (`D = 2, A = 2, N_m = 2, n = 1,
m = 0`), local gauge invariance holds identically off-shell for all smooth gauge fields `A'`,
matter fields `χ'`, and gauge parameters `ε` (`K = 0`), and `A_field c 0 = A_field c 1` everywhere
(eliminating any `A_μ^c` vs `A_ν^c` dependence), yet at `(a, μ₁, x) = (1, 0, 0)` the true
lowest-order coefficient `j_1^0(0) = -1` while the printed `C^{abc}` ordering has `C^{1 b c} = 0`
and evaluates to `0 ≠ -1`. -/
theorem erratum_eq288_lie_index_counterexample :
    ∃ (C : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (L_m : JetFiber 2 (2 * 2 + 2) 1 → ℝ)
      (A_field : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (χ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (f_m : (Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) → SymCoeff 2 2 2 0),
      (∀ a b c, C a b c = -C a c b) ∧
      C 0 0 1 = 1 ∧
      (∀ b c, C 1 b c = 0) ∧
      ContDiff ℝ ∞ L_m ∧
      (∀ b ν, ContDiff ℝ ∞ (A_field b ν)) ∧
      (∀ I, ContDiff ℝ ∞ (χ I)) ∧
      (∀ χ' : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ, (∀ I, ContDiff ℝ ∞ (χ' I)) →
        (∀ I a k μ, ContDiff ℝ ∞ (f_m χ' I a k μ)) ∧
        (∀ I a k y, IsTotallySymmetric (fun α ↦ f_m χ' I a k α y))) ∧
      (∀ (A' : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
        (χ' : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
        (ε : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ b ν, ContDiff ℝ ∞ (A' b ν)) → (∀ I, ContDiff ℝ ∞ (χ' I)) →
        (∀ a, ContDiff ℝ ∞ (ε a)) →
        ∀ y,
          ∑ K : Fin (2 * 2 + 2),
            eulerLagrangeExpr L_m (gaugeMatterConfig A' χ') K y *
              localSymmetryVariation (gaugeMatterSymCoeff 1 C A' (f_m χ')) ε K y -
            spacetimeDiv (expandedCurrent
              (fullNoetherJetCoeff L_m (gaugeMatterConfig A' χ')
                (gaugeMatterSymCoeff 1 C A' (f_m χ')) 0 0) ε) y = 0) ∧
      (∀ c μ ν y, A_field c μ y = A_field c ν y) ∧
      fullNoetherJetCoeff L_m (gaugeMatterConfig A_field χ)
        (gaugeMatterSymCoeff 1 C A_field (f_m χ)) 0 0 1 0 (fun _ ↦ 0) 0 = -1 ∧
      (1 * ∑ b : Fin 2, ∑ c : Fin 2, C 1 b c * ∑ ν : Fin 2,
          (-1 : ℝ) * lagrangianJetPartial L_m (Fin.castAdd 2 (finProdFinEquiv (b, ν))) 1
            (fun _ ↦ 0) (jetProlongation (gaugeMatterConfig A_field χ) 0) *
          A_field c ν 0) +
        (∑ I : Fin 2, (-1 : ℝ) * lagrangianJetPartial L_m (Fin.natAdd (2 * 2) I) 1
            (fun _ ↦ 0) (jetProlongation (gaugeMatterConfig A_field χ) 0) *
          f_m χ I 1 0 Fin.elim0 0) = 0 := by
  refine ⟨aff1StructureConstants, bf2DLagrangian, aff1WitnessA, aff1WitnessChi, bfMatterSymCoeff,
    aff1StructureConstants_skew23, by simp [aff1StructureConstants],
    fun b c ↦ by simp [aff1StructureConstants], contDiff_top_bf2DLagrangian,
    fun _ _ ↦ contDiff_const, fun _ ↦ contDiff_const, ?_, ?_, fun _ _ _ _ ↦ rfl, ?_, ?_⟩
  · intro χ' hχ'
    refine ⟨fun I a k μ ↦ ?_, fun _ _ _ _ _ _ ↦ rfl⟩
    change ContDiff ℝ ∞ (fun y ↦ -∑ e : Fin 2, aff1StructureConstants e I a * χ' e y)
    exact (ContDiff.sum fun e _ ↦ contDiff_const.mul (hχ' e)).neg
  · intro A' χ' ε hA' hχ' hε y
    refine offShell_gauge_invariance_of_fderiv_zero contDiff_top_bf2DLagrangian
      aff1StructureConstants A' χ' (bfMatterSymCoeff χ') ε hA' hχ' (fun I a k μ ↦ by
        change ContDiff ℝ ∞ (fun z ↦ -∑ e : Fin 2, aff1StructureConstants e I a * χ' e z)
        exact (ContDiff.sum fun e _ ↦ contDiff_const.mul (hχ' e)).neg) hε y ?_
    rw [(hasFDerivAt_bf2DLagrangian (jetProlongation (gaugeMatterConfig A' χ') y)).fderiv]
    simp only [bf2DLagrangianDeriv, sum_apply, add_apply, smul_apply, smul_eq_mul]
    have hδχ : ∀ d : Fin 2, jetProjCLM 2 2 (Fin.natAdd 4 d) 0 Fin.elim0
        (jetProlongation (localSymmetryVariation
          (gaugeMatterSymCoeff 1 aff1StructureConstants A' (bfMatterSymCoeff χ')) ε) y) =
        -∑ e : Fin 2, ∑ a : Fin 2, aff1StructureConstants e d a * χ' e y * ε a y := fun d ↦ by
      change iteratedPartial Fin.elim0 (localSymmetryVariation
        (gaugeMatterSymCoeff 1 aff1StructureConstants A' (bfMatterSymCoeff χ')) ε
        (Fin.natAdd (2 * 2) d)) y = _
      rw [iteratedPartial_zero_order, localSymmetryVariation_gaugeMatterSymCoeff_matter,
        localSymmetryVariation_apply]
      have hterm : ∀ a : Fin 2, (∑ k : Fin (0 + 1), ∑ μ : Fin k.1 → Fin 2,
          bfMatterSymCoeff χ' d a k μ y * iteratedPartial μ (ε a) y) =
          -(∑ e : Fin 2, aff1StructureConstants e d a * χ' e y * ε a y) := fun a ↦ by
        rw [Fin.sum_univ_one]
        have hk0 : (0 : Fin (0 + 1)).1 = 0 := rfl
        have hμ0 : ∀ μ : Fin (0 : Fin (0 + 1)).1 → Fin 2, μ = Fin.elim0 ∘ finCongr hk0 :=
          fun μ ↦ funext fun t ↦ absurd t.2 (by omega)
        rw [Finset.sum_eq_single (Fin.elim0 ∘ finCongr hk0) (fun μ _ h ↦ absurd (hμ0 μ) h)
          (fun h ↦ absurd (Finset.mem_univ _) h), iteratedPartial_of_val_zero hk0]
        simp [bfMatterSymCoeff]; ring
      simp_rw [hterm, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
    have hχv : ∀ d : Fin 2,
        jetProlongation (n := 1) (gaugeMatterConfig A' χ') y (Fin.natAdd 4 d) 0 Fin.elim0 =
          χ' d y := fun d ↦ by
      change iteratedPartial Fin.elim0 (gaugeMatterConfig A' χ' (Fin.natAdd (2 * 2) d)) y = _
      rw [iteratedPartial_zero_order, gaugeMatterConfig_matter]
    have hvarF : ∀ d : Fin 2,
        jetYMFieldStrengthDeriv aff1StructureConstants
            (jetProlongation (gaugeMatterConfig A' χ') y) d
            (jetProlongation (localSymmetryVariation
              (gaugeMatterSymCoeff 1 aff1StructureConstants A' (bfMatterSymCoeff χ')) ε) y) =
          ∑ c : Fin 2, ∑ a : Fin 2, aff1StructureConstants d c a *
            jetYMFieldStrength aff1StructureConstants
              (jetProlongation (gaugeMatterConfig A' χ') y) c * ε a y := fun d ↦
      jetYMFieldStrength_gauge_variation aff1StructureConstants aff1StructureConstants_skew23
        aff1StructureConstants_jacobi hA' hε d y
    simp only [hδχ, hχv, hvarF]
    simp_rw [mul_neg, Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    have hA : (∑ d : Fin 2, -(∑ e : Fin 2, ∑ a : Fin 2,
          jetYMFieldStrength aff1StructureConstants
            (jetProlongation (gaugeMatterConfig A' χ') y) d *
          (aff1StructureConstants e d a * χ' e y * ε a y))) =
        -(∑ e : Fin 2, ∑ d : Fin 2, ∑ a : Fin 2,
          χ' e y * (aff1StructureConstants e d a *
            jetYMFieldStrength aff1StructureConstants
              (jetProlongation (gaugeMatterConfig A' χ') y) d * ε a y)) := by
      rw [Finset.sum_neg_distrib, neg_inj, Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun d _ ↦
        Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hA, neg_add_cancel]
  · have hA0 : ∀ b ν, ContDiff ℝ ∞ (aff1WitnessA b ν) := fun _ _ ↦ contDiff_const
    have hχ0 : ∀ I, ContDiff ℝ ∞ (aff1WitnessChi I) := fun _ ↦ contDiff_const
    rw [gauge_lowest_order_current_eq 1 aff1StructureConstants contDiff_top_bf2DLagrangian
      hA0 hχ0 (bfMatterSymCoeff aff1WitnessChi) 0 1 0 0, Pi.zero_apply, add_zero]
    have hm1 : ∀ I : Fin 2,
        (∑ j : Fin 1, ∑ i : Fin (j.1 + 1),
          (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
            ∑ β : Fin i.1 → Fin 2, ∑ γ : Fin (j.1 - i.1) → Fin 2,
              iteratedPartial β (fun y ↦
                lagrangianJetPartial bf2DLagrangian (Fin.natAdd (2 * 2) I)
                  ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                  ((Fin.cons (0 : Fin 2) (Fin.append β γ)) ∘ finCongr (by
                    have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                    change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                  (jetProlongation (gaugeMatterConfig aff1WitnessA aff1WitnessChi) y) *
                iteratedPartial γ (bfMatterSymCoeff aff1WitnessChi I 1 0 Fin.elim0) y) 0) =
        0 := fun I ↦ by
      rw [sum_fin1_bvert_eval (fun k μ y ↦ lagrangianJetPartial bf2DLagrangian
        (Fin.natAdd (2 * 2) I) k μ
        (jetProlongation (gaugeMatterConfig aff1WitnessA aff1WitnessChi) y))]
      rw [show Fin.natAdd (2 * 2) I = Fin.natAdd 4 I from rfl,
        lagrangianJetPartial_bf2DLagrangian_matter _ I 0, zero_mul, neg_zero]
    have hg1 : ∀ (b c : Fin 2) (ν : Fin 2),
        (∑ j : Fin 1, ∑ i : Fin (j.1 + 1),
          (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
            ∑ β : Fin i.1 → Fin 2, ∑ γ : Fin (j.1 - i.1) → Fin 2,
              iteratedPartial β (fun y ↦
                lagrangianJetPartial bf2DLagrangian (Fin.castAdd 2 (finProdFinEquiv (b, ν)))
                  ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                  ((Fin.cons (0 : Fin 2) (Fin.append β γ)) ∘ finCongr (by
                    have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                    change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                  (jetProlongation (gaugeMatterConfig aff1WitnessA aff1WitnessChi) y) *
                iteratedPartial γ (aff1WitnessA c ν) y) 0) =
        -(if b = 0 ∧ ν = 1 then aff1WitnessA c ν 0 else 0) := fun b c ν ↦ by
      rw [sum_fin1_bvert_eval (fun k μ y ↦ lagrangianJetPartial bf2DLagrangian
        (Fin.castAdd 2 (finProdFinEquiv (b, ν))) k μ
        (jetProlongation (gaugeMatterConfig aff1WitnessA aff1WitnessChi) y))]
      change -(lagrangianJetPartial bf2DLagrangian (gmIdx b ν) 1 (fun _ ↦ 0) _ * _) = _
      rw [lagrangianJetPartial_bf2DLagrangian_gauge]
      have hχ : jetProlongation (n := 1) (gaugeMatterConfig aff1WitnessA aff1WitnessChi) 0
          (Fin.natAdd 4 b) 0 Fin.elim0 = aff1WitnessChi b 0 := by
        change iteratedPartial Fin.elim0 (gaugeMatterConfig aff1WitnessA aff1WitnessChi
          (Fin.natAdd (2 * 2) b)) 0 = _
        rw [iteratedPartial_zero_order, gaugeMatterConfig_matter]
      rw [hχ]; fin_cases b <;> fin_cases ν <;> simp [aff1WitnessChi]
    simp_rw [hm1, hg1]
    simp [Fin.sum_univ_two, aff1StructureConstants, aff1WitnessA]
  · have hmg : ∀ I : Fin 2,
        lagrangianJetPartial bf2DLagrangian (Fin.natAdd (2 * 2) I) 1 (fun _ ↦ 0)
          (jetProlongation (gaugeMatterConfig aff1WitnessA aff1WitnessChi) 0) = 0 := fun I ↦
      lagrangianJetPartial_bf2DLagrangian_matter _ I 0
    simp_rw [hmg]; simp [aff1StructureConstants]

end Papers.arxiv_2508_10540
