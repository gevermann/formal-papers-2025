module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "A Continuous Analogue for
   Young Diagrams", arXiv:2507.14460 (v1), https://arxiv.org/abs/2507.14460v1. Original paper
   copyright (c) 2025 Rafael Díaz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2507_14460.ContinuousDiagrams
public import Papers.arxiv_2507_14460.QGeneratingFunctions
public import Papers.arxiv_2507_14460.SimplexIntegrals
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# $z$-Volume of Continuous Young Diagrams

This module formalizes Theorems 22, 23, and Corollary 24 from Section 7 of Rafael
Díaz, *A Continuous Analogue for Young Diagrams* (`arXiv:2507.14460v1`, `cafd.tex`, lines 861–953)
in Lean 4 with standard Lean axioms, together with area bridges to `ContinuousDiagrams` and
`QGeneratingFunctions` and a recursion counterexample witness:

- **Area and `domainZVolume` bridges**: `polytopeDiagramArea`,
  `polytopeDiagramArea_eq_coordDiagramArea`, `polytopeDiagramArea_eq_diagramArea`,
  `sliceZVolume`, `sliceZVolume_eq_domainZVolume`, and `sliceZVolume_eq_domainZVolume_coord`.
- **Theorem 22 (`\label{22}`, `cafd.tex`, lines 861–885)**: `sliceZVolume_one` and
  `hasSum_sliceZVolume`.
- **Theorem 23 (`cafd.tex`, lines 891–931)**: `totalZVolume`, `totalZVolume_eq_tsum_antidiag`,
  and `totalZVolume_eq_tsum_egf_z`.
- **Corollary 24 (`cafd.tex`, lines 934–953)**: `totalZVolume_le_besselI_zero` and
  `totalZVolume_half_le_besselI_zero`.
- **Example 7 recursion counterexample (`cafd.tex`, line 212)**:
  `erratum_example7_recursion_counterexample` (showing the naive $T_{1, i}$ formula fails for
  $U_{2, 4}$).
-/

@[expose] public section

namespace Papers.arxiv_2507_14460

open MeasureTheory Set
open scoped Topology Interval

/-! ### $z$-Volume of $\mathrm{D}_n(x, y)$ and $\mathrm{D}(x, y)$ -/

/-- Area functional on Cartesian coordinates $(u, v) \in \Delta^{n-1}_x \times \Delta^{n-1}_y$. -/
def polytopeDiagramArea {n : ℕ} (x y : ℝ) (u v : Fin (n - 1) → ℝ) : ℝ :=
  ∑ i : Fin n,
    (if h : i.val = n - 1 then x else u ⟨i.val, by omega⟩) *
      stepDiff y v ⟨i.val, by omega⟩

/-- On Cartesian coordinates for $n \ge 1$, `polytopeDiagramArea` agrees with
`coordDiagramArea`. -/
theorem polytopeDiagramArea_eq_coordDiagramArea {n : ℕ} (hn : 1 ≤ n) (x y : ℝ)
    (u v : Fin (n - 1) → ℝ) :
    polytopeDiagramArea x y u v = coordDiagramArea x y u v := by
  unfold polytopeDiagramArea
  rw [coordDiagramArea_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.val < n := i.isLt
  rw [coordExtX_apply, coordExtY_apply, coordExtY_apply, stepDiff_def]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  congr 1
  · split_ifs <;> first | rfl | omega
  · congr 1
    · split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega

/-- Evaluating `polytopeDiagramArea` at the Cartesian coordinates of a directed path `p` equals
`diagramArea p`. -/
theorem polytopeDiagramArea_eq_diagramArea {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (p : DirectedPath n x y) :
    polytopeDiagramArea x y (directedPathCoordEquiv hn hx hy p).1.1
        (directedPathCoordEquiv hn hx hy p).1.2 =
      diagramArea p :=
  (polytopeDiagramArea_eq_coordDiagramArea hn x y _ _).trans
    (diagramArea_eq_coordDiagramArea hn hx hy p).symm

/-- The $z$-volume $\mathrm{vol}_z(\mathrm{D}_n(x, y)) = \int_{\mathrm{D}_n(x, y)}
e^{-z\,\mathrm{area}}\,dx\,dy$. -/
noncomputable def sliceZVolume (n : ℕ) (x y z : ℝ) : ℝ :=
  ∫ uv in diagramCoordPolytope n x y, Real.exp (-z * polytopeDiagramArea x y uv.1 uv.2)

/-- Expression of `sliceZVolume` as a compact-domain $z$-volume `domainZVolume`. -/
theorem sliceZVolume_eq_domainZVolume (n : ℕ) (x y z : ℝ) :
    sliceZVolume n x y z =
      domainZVolume volume (diagramCoordPolytope n x y)
        (fun uv ↦ polytopeDiagramArea x y uv.1 uv.2) z := by
  rw [sliceZVolume, domainZVolume_def]

/-- For $n \ge 1$, `sliceZVolume` equals `domainZVolume` with area functional
`coordDiagramArea`. -/
theorem sliceZVolume_eq_domainZVolume_coord {n : ℕ} (hn : 1 ≤ n) (x y z : ℝ) :
    sliceZVolume n x y z =
      domainZVolume volume (diagramCoordPolytope n x y)
        (fun uv ↦ coordDiagramArea x y uv.1 uv.2) z := by
  rw [sliceZVolume_eq_domainZVolume, domainZVolume_def, domainZVolume_def]
  refine MeasureTheory.setIntegral_congr_fun ?_ fun uv _ ↦ ?_
  · rw [diagramCoordPolytope_def]
    exact (measurableSet_orderedSimplex (n - 1) x).prod (measurableSet_orderedSimplex (n - 1) y)
  · rw [polytopeDiagramArea_eq_coordDiagramArea hn]

/-- Base-slice $z$-volume for $n = 1$: $\mathrm{vol}_z(\mathrm{D}_1(x, y)) = e^{-xyz}$. -/
theorem sliceZVolume_one (x y z : ℝ) :
    sliceZVolume 1 x y z = Real.exp (-x * y * z) := by
  have hpoly : diagramCoordPolytope 1 x y = Set.univ :=
    Set.eq_univ_of_forall fun ⟨u, v⟩ ↦
      ⟨⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
       ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  have harea : ∀ uv : (Fin 0 → ℝ) × (Fin 0 → ℝ),
      polytopeDiagramArea (n := 1) x y uv.1 uv.2 = x * y := by
    intro uv; simp [polytopeDiagramArea]
  have huniv0 : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 := by
    have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ ↦ Set.univ := by
      ext; simp
    rw [hpi, MeasureTheory.volume_pi_pi]; simp
  have huniv : (volume (Set.univ : Set ((Fin 0 → ℝ) × (Fin 0 → ℝ)))) = 1 := by
    rw [← Set.univ_prod_univ, Measure.volume_eq_prod, Measure.prod_prod, huniv0, one_mul]
  simp_rw [sliceZVolume, hpoly, harea]
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real, huniv]
  simp [mul_left_comm, mul_comm]

private lemma integrableOn_orderedSimplex_of_continuous {k : ℕ} (x : ℝ)
    {f : (Fin k → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (orderedSimplex k x) volume :=
  hf.continuousOn.integrableOn_compact (isCompact_orderedSimplex k x)

private lemma continuous_finset_sum_local {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_univ_local {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∏ i, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hf a).mul ih
  exact h Finset.univ

private lemma continuous_stepDiff_local {k : ℕ} (x : ℝ) (j : Fin (k + 1)) :
    Continuous fun u : Fin k → ℝ ↦ stepDiff x u j := by
  simp_rw [stepDiff_def]; split_ifs <;> continuity

private lemma continuous_polytopeDiagramArea {n : ℕ} (x y : ℝ) :
    Continuous fun uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦
      polytopeDiagramArea x y uv.1 uv.2 := by
  unfold polytopeDiagramArea
  refine continuous_finset_sum_local Finset.univ _ fun i _ ↦ Continuous.mul ?_ ?_
  · split_ifs
    · exact continuous_const
    · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_stepDiff_local y ⟨i.val, by omega⟩).comp continuous_snd

private lemma stepDiff_snoc_castSucc_local {k : ℕ} (x t : ℝ) (v : Fin k → ℝ) (i : Fin (k + 1)) :
    stepDiff x (Fin.snoc v t) i.castSucc = stepDiff t v i := by
  rw [stepDiff_def, stepDiff_def]; simp only [Fin.val_castSucc]
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp only [Fin.val_last, Nat.ne_of_lt (Nat.lt_succ_self k), ↓reduceDIte]
    rw [show (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k from rfl, Fin.snoc_last]
    split_ifs with hk; · rfl
    · rw [show (⟨k - 1, by omega⟩ : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).castSucc from rfl,
        Fin.snoc_castSucc]
  · simp only [Fin.val_castSucc, Nat.ne_of_lt r.isLt, Nat.ne_of_lt (Nat.lt_succ_of_lt r.isLt),
      ↓reduceDIte]
    rw [show (⟨r.val, by omega⟩ : Fin (k + 1)) = r.castSucc from rfl, Fin.snoc_castSucc]
    split_ifs with hr; · rfl
    · rw [show (⟨r.val - 1, by omega⟩ : Fin (k + 1)) =
        (⟨r.val - 1, by omega⟩ : Fin k).castSucc from rfl, Fin.snoc_castSucc]

private lemma stepDiff_snoc_last_local {k : ℕ} (x t : ℝ) (v : Fin k → ℝ) :
    stepDiff x (Fin.snoc v t) (Fin.last (k + 1)) = x - t := by
  rw [stepDiff_def]
  simp only [Fin.val_last, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  rw [show (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k from Fin.ext (by simp),
    Fin.snoc_last]

private lemma sum_stepDiff (m : ℕ) (y : ℝ) (v : Fin m → ℝ) :
    ∑ i : Fin (m + 1), stepDiff y v i = y := by
  induction m generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hv_eq : Fin.snoc (Fin.init v) (v (Fin.last k)) = v := Fin.snoc_init_self v
    have hinit : ∑ i : Fin (k + 1), stepDiff y v i.castSucc =
        ∑ i : Fin (k + 1), stepDiff (v (Fin.last k)) (Fin.init v) i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← hv_eq]
      exact stepDiff_snoc_castSucc_local y (v (Fin.last k)) (Fin.init v) i
    have hlast : stepDiff y v (Fin.last (k + 1)) = y - v (Fin.last k) := by
      conv_lhs => rw [← hv_eq]
      exact stepDiff_snoc_last_local y (v (Fin.last k)) (Fin.init v)
    rw [hinit, ih, hlast, add_sub_cancel]

private lemma polytopeDiagramArea_bounds {m : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {uv : (Fin m → ℝ) × (Fin m → ℝ)} (huv : uv ∈ diagramCoordPolytope (m + 1) x y) :
    0 ≤ polytopeDiagramArea (n := m + 1) x y uv.1 uv.2 ∧
      polytopeDiagramArea (n := m + 1) x y uv.1 uv.2 ≤ x * y := by
  rcases huv with ⟨hu, hv⟩
  dsimp only [polytopeDiagramArea]
  have hnonneg : ∀ i : Fin (m + 1),
      0 ≤ (if h : i.val = m + 1 - 1 then x else uv.1 ⟨i.val, by omega⟩) *
        stepDiff y uv.2 ⟨i.val, by omega⟩ := by
    intro i
    refine mul_nonneg ?_ (stepDiff_nonneg hy hv ⟨i.val, by omega⟩)
    split_ifs
    · exact hx
    · exact hu.1 _
  have hle_x : ∀ i : Fin (m + 1),
      (if h : i.val = m + 1 - 1 then x else uv.1 ⟨i.val, by omega⟩) *
        stepDiff y uv.2 ⟨i.val, by omega⟩ ≤ x * stepDiff y uv.2 i := by
    intro i
    have hstep : stepDiff y uv.2 ⟨i.val, by omega⟩ = stepDiff y uv.2 i := rfl
    rw [hstep]
    refine mul_le_mul_of_nonneg_right ?_ (stepDiff_nonneg hy hv i)
    split_ifs
    · exact le_rfl
    · exact hu.2.2 _
  refine ⟨Finset.sum_nonneg fun i _ ↦ hnonneg i, ?_⟩
  calc
    (∑ i : Fin (m + 1),
        (if h : i.val = m + 1 - 1 then x else uv.1 ⟨i.val, by omega⟩) *
          stepDiff y uv.2 ⟨i.val, by omega⟩)
      ≤ ∑ i : Fin (m + 1), x * stepDiff y uv.2 i := Finset.sum_le_sum fun i _ ↦ hle_x i
    _ = x * ∑ i : Fin (m + 1), stepDiff y uv.2 i := by rw [← Finset.mul_sum]
    _ = x * y := by rw [sum_stepDiff]

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨?_, ?_⟩
    · have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hfun]
      exact ha_int.add hs_int
    · simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add ha_int hs_int, hs_eq]

/-- Series expansion for the $n$-block $z$-volume ($n \ge 2$, $x, y \ge 0$):
$\mathrm{vol}_z(\mathrm{D}_n(x, y)) = x^{n-1} y^{n-1} \sum_{l=0}^\infty
\frac{(l + n) d_{n, l}}{(l + n - 1)!} (-xyz)^l$. -/
theorem hasSum_sliceZVolume {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) :
    HasSum (fun l : ℕ ↦
      x ^ (n - 1) * y ^ (n - 1) *
        ((((l + n : ℕ) : ℝ) * (dCoeff n l : ℝ)) / (((l + n - 1).factorial : ℕ) : ℝ)) *
          (-x * y * z) ^ l)
      (sliceZVolume n x y z) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hpoly : diagramCoordPolytope (m + 2) x y =
      orderedSimplex (m + 1) x ×ˢ orderedSimplex (m + 1) y := rfl
  have hmeas : MeasurableSet (diagramCoordPolytope (m + 2) x y) := by
    rw [hpoly]
    exact (measurableSet_orderedSimplex (m + 1) x).prod (measurableSet_orderedSimplex (m + 1) y)
  have hfin : volume (diagramCoordPolytope (m + 2) x y) ≠ ⊤ := by
    rw [hpoly, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top
      (isCompact_orderedSimplex (m + 1) x).measure_lt_top.ne
      (isCompact_orderedSimplex (m + 1) y).measure_lt_top.ne
  have hdom := hasSum_domainZVolume volume hmeas hfin
    (continuous_polytopeDiagramArea x y).measurable
    (mul_nonneg hx hy) (fun uv huv ↦ by
      have hb := polytopeDiagramArea_bounds (m := m + 1) hx hy huv
      rw [abs_of_nonneg hb.1]; exact hb.2) z
  refine hdom.congr_fun fun l ↦ ?_
  have hint_expand :
      (∫ uv in diagramCoordPolytope (m + 2) x y,
        polytopeDiagramArea (n := m + 2) x y uv.1 uv.2 ^ l) =
      ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (m + 2))) l,
        (Nat.multinomial Finset.univ c : ℝ) *
          (x ^ (c (Fin.last (m + 1))) *
            ∫ u in orderedSimplex (m + 1) x, ∏ i : Fin (m + 1), u i ^ c i.castSucc) *
          (∫ v in orderedSimplex (m + 1) y, ∏ j : Fin (m + 2), stepDiff y v j ^ c j) := by
    have hpow : ∀ uv : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ),
        polytopeDiagramArea (n := m + 2) x y uv.1 uv.2 ^ l =
          ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (m + 2))) l,
            (Nat.multinomial Finset.univ c : ℝ) *
              (x ^ (c (Fin.last (m + 1))) * ∏ i : Fin (m + 1), uv.1 i ^ c i.castSucc) *
              (∏ j : Fin (m + 2), stepDiff y uv.2 j ^ c j) := by
      intro uv
      rw [polytopeDiagramArea, Finset.sum_pow_eq_sum_piAntidiag]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
      have hlast_c : (if h : (Fin.last (m + 1)).val = m + 2 - 1 then x
          else uv.1 ⟨(Fin.last (m + 1)).val, by omega⟩) ^ c (Fin.last (m + 1)) =
          x ^ c (Fin.last (m + 1)) := by
        simp
      have hinit_c : ∀ i : Fin (m + 1),
          (if h : i.castSucc.val = m + 2 - 1 then x
            else uv.1 ⟨i.castSucc.val, by omega⟩) ^ c i.castSucc =
            uv.1 i ^ c i.castSucc := by
        intro i
        split_ifs with h
        · simp at h; omega
        · rfl
      simp_rw [hinit_c, hlast_c]
      change ↑(Nat.multinomial Finset.univ c) *
          ((∏ x, uv.1 x ^ c x.castSucc) * x ^ c (Fin.last (m + 1)) *
            ∏ x, stepDiff y uv.2 x ^ c x) = _
      ring
    simp_rw [hpow]
    rw [(integrable_and_integral_finset_sum _ _ fun c _ ↦ ?_).2]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp_rw [mul_assoc]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hpoly,
        Measure.volume_eq_prod]
      exact congrArg
        (fun I ↦ (Nat.multinomial Finset.univ c : ℝ) * (x ^ c (Fin.last (m + 1)) * I))
        (MeasureTheory.setIntegral_prod_mul
          (fun u : Fin (m + 1) → ℝ ↦ ∏ i, u i ^ c i.castSucc)
          (fun v : Fin (m + 1) → ℝ ↦ ∏ j, stepDiff y v j ^ c j)
          (orderedSimplex (m + 1) x) (orderedSimplex (m + 1) y))
    · have hc_cont : Continuous fun uv : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
          (Nat.multinomial Finset.univ c : ℝ) *
            (x ^ c (Fin.last (m + 1)) * ∏ i : Fin (m + 1), uv.1 i ^ c i.castSucc) *
            ∏ j : Fin (m + 2), stepDiff y uv.2 j ^ c j := by
        refine Continuous.mul (continuous_const.mul (continuous_const.mul ?_)) ?_
        · exact (continuous_prod_univ_local (fun (i : Fin (m + 1)) (u : Fin (m + 1) → ℝ) ↦
            u i ^ c i.castSucc) (fun i ↦ (continuous_apply i).pow _)).comp continuous_fst
        · exact (continuous_prod_univ_local (fun (j : Fin (m + 2)) (v : Fin (m + 1) → ℝ) ↦
            stepDiff y v j ^ c j) (fun j ↦ (continuous_stepDiff_local y j).pow _)).comp
            continuous_snd
      rw [hpoly]
      exact hc_cont.continuousOn.integrableOn_compact
        ((isCompact_orderedSimplex (m + 1) x).prod (isCompact_orderedSimplex (m + 1) y))
  rw [hint_expand, Finset.sum_mul, Finset.sum_div, dCoeff_eq_sum_piAntidiag (by omega) l]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hinit_eq : ∀ i : Fin (m + 1), c i.castSucc = Fin.init c i := fun _ ↦ rfl
  simp_rw [hinit_eq]
  rw [integral_orderedSimplex_monomial (m + 1) (Fin.init c) hx,
    integral_orderedSimplex_stepDiff_monomial (m + 1) c hy]
  have hinit_sum : ∑ i : Fin (m + 1), Fin.init c i = ∑ i : Fin (m + 1), c i.castSucc := rfl
  have htot_c : ∑ j : Fin (m + 2), c j = l := (Finset.mem_piAntidiag.mp hc).1
  rw [totalDeg_def, hinit_sum, htot_c]
  have hmult : (Nat.multinomial Finset.univ c : ℝ) *
      ((∏ j : Fin (m + 2), (c j).factorial : ℕ) : ℝ) = (l.factorial : ℝ) := by
    have hnat :
        Nat.multinomial Finset.univ c * ∏ j : Fin (m + 2), (c j).factorial = l.factorial := by
      rw [← htot_c, mul_comm]
      exact Nat.multinomial_spec Finset.univ c
    exact_mod_cast hnat
  have hprod_split :
      (∏ j : Fin (m + 2), (((∑ r ∈ Finset.univ.filter (fun r : Fin (m + 2) ↦ r ≤ j), c r) +
        j.val + 1 : ℕ) : ℝ)) =
      (∏ i : Fin (m + 1), ((prefixSum (Fin.init c) i + i.val + 1 : ℕ) : ℝ)) *
        ((l + (m + 2) : ℕ) : ℝ) := by
    have hnat :
        (∏ j : Fin (m + 2), ((∑ r ∈ Finset.univ.filter (fun r : Fin (m + 2) ↦ r ≤ j), c r) +
          j.val + 1)) =
        (∏ i : Fin (m + 1), (prefixSum (Fin.init c) i + i.val + 1)) * (l + (m + 2)) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 2
        rw [prefixSum_def]
        refine Finset.sum_bij (fun r hr ↦ r.castPred (by
          have hle := (Finset.mem_filter.mp hr).2
          intro hlast; rw [hlast] at hle; exact not_le_of_gt (Fin.castSucc_lt_last i) hle))
          ?_ ?_ ?_ ?_
        · intro r hr
          refine Finset.mem_Iic.mpr ?_
          rw [← Fin.castSucc_le_castSucc_iff, Fin.castSucc_castPred]
          exact (Finset.mem_filter.mp hr).2
        · intro r₁ _ r₂ _ h
          simpa [Fin.castSucc_castPred] using congrArg Fin.castSucc h
        · intro r hr
          exact ⟨r.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp hr)⟩,
            Fin.castPred_castSucc _⟩
        · intro r hr
          have hne : r ≠ Fin.last (m + 1) := by
            have hle := (Finset.mem_filter.mp hr).2
            intro hlast; rw [hlast] at hle; exact not_le_of_gt (Fin.castSucc_lt_last i) hle
          have hcast : (r.castPred hne).castSucc = r := Fin.castSucc_castPred r hne
          conv_lhs => rw [← hcast]
          rfl
      · have hall :
            Finset.univ.filter (fun r : Fin (m + 2) ↦ r ≤ Fin.last (m + 1)) = Finset.univ := by
          ext r; simp [Fin.le_last]
        rw [hall, htot_c]; simp; omega
    exact_mod_cast hnat
  push_cast at hprod_split
  have h1 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have h2 : ((l + (m + 2) - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (l : ℝ) + ((m : ℝ) + 2) ≠ 0 := by positivity
  have h4 : (∏ i : Fin (m + 1), ((prefixSum (Fin.init c) i + i.val + 1 : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (by omega)
  have hsum_split : (∑ i : Fin (m + 1), c i.castSucc) + c (Fin.last (m + 1)) = l := by
    rw [← Fin.sum_univ_castSucc, htot_c]
  have hx_pow : x ^ c (Fin.last (m + 1)) * x ^ ((∑ i : Fin (m + 1), c i.castSucc) + (m + 1)) =
      x ^ (m + 1) * x ^ l := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hy_pow : y ^ (l + (m + 1)) = y ^ (m + 1) * y ^ l := by
    rw [← pow_add]; congr 1; omega
  have hz_pow : (-x * y * z) ^ l = x ^ l * y ^ l * (-z) ^ l := by
    rw [show -x * y * z = x * y * (-z) by ring, mul_pow, mul_pow]
  have hidx_eq : l + (m + 1) = l + (m + 2) - 1 := by omega
  rw [hprod_split, hidx_eq, hz_pow]
  symm
  calc
    (Nat.multinomial Finset.univ c : ℝ) *
        (x ^ c (Fin.last (m + 1)) *
          (x ^ ((∑ i : Fin (m + 1), c i.castSucc) + (m + 1)) /
            (∏ i : Fin (m + 1), ((prefixSum (Fin.init c) i + i.val + 1 : ℕ) : ℝ)))) *
        (((∏ j : Fin (m + 2), (c j).factorial : ℕ) : ℝ) / ((l + (m + 2) - 1).factorial : ℝ) *
          y ^ (l + (m + 2) - 1)) * (-z) ^ l / (l.factorial : ℝ)
      = ((Nat.multinomial Finset.univ c : ℝ) * ((∏ j : Fin (m + 2), (c j).factorial : ℕ) : ℝ)) /
          (l.factorial : ℝ) *
          (x ^ c (Fin.last (m + 1)) * x ^ ((∑ i : Fin (m + 1), c i.castSucc) + (m + 1))) *
          y ^ (l + (m + 2) - 1) * (-z) ^ l /
          ((∏ i : Fin (m + 1), ((prefixSum (Fin.init c) i + i.val + 1 : ℕ) : ℝ)) *
            ((l + (m + 2) - 1).factorial : ℝ)) := by ring
    _ = 1 * (x ^ (m + 1) * x ^ l) * (y ^ (m + 1) * y ^ l) * (-z) ^ l /
          ((∏ i : Fin (m + 1), ((prefixSum (Fin.init c) i + i.val + 1 : ℕ) : ℝ)) *
            ((l + (m + 2) - 1).factorial : ℝ)) := by
        rw [hmult, div_self h1, hx_pow, ← hidx_eq, hy_pow]
    _ = x ^ (m + 1) * y ^ (m + 1) *
          ((((l : ℝ) + ((m : ℝ) + 2)) *
            (1 / ((∏ i : Fin (m + 1), ((prefixSum (Fin.init c) i + i.val + 1 : ℕ) : ℝ)) *
              ((l : ℝ) + ((m : ℝ) + 2))))) /
            ((l + (m + 2) - 1).factorial : ℝ)) *
          (x ^ l * y ^ l * (-z) ^ l) := by
        field_simp
    _ = x ^ (m + 1) * y ^ (m + 1) *
          ((((l : ℝ) + ((m : ℝ) + 2)) *
            (1 / ((∏ i : Fin (m + 1), ((prefixSum (Fin.init c) i : ℝ) + (i.val : ℝ) + 1)) *
              ((l : ℝ) + ((m : ℝ) + 2))))) /
            ((l + (m + 2) - 1).factorial : ℝ)) *
          (x ^ l * y ^ l * (-z) ^ l) := by
        push_cast; rfl

/-- Total $z$-volume $\mathrm{vol}_z(\mathrm{D}(x, y)) = \sum_{n=1}^\infty
\mathrm{vol}_z(\mathrm{D}_n(x, y))$. -/
noncomputable def totalZVolume (x y z : ℝ) : ℝ :=
  ∑' n : ℕ, sliceZVolume (n + 1) x y z

private lemma sliceZVolume_abs_le_exp {n : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) :
    |sliceZVolume (n + 1) x y z| ≤
      Real.exp (|z| * (x * y)) * ((x ^ n / (n.factorial : ℝ)) * (y ^ n / (n.factorial : ℝ))) := by
  have hpoly : diagramCoordPolytope (n + 1) x y = orderedSimplex n x ×ˢ orderedSimplex n y := rfl
  have hnonneg_int : 0 ≤ sliceZVolume (n + 1) x y z :=
    MeasureTheory.setIntegral_nonneg_of_ae
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [abs_of_nonneg hnonneg_int]
  have hmeas : MeasurableSet (diagramCoordPolytope (n + 1) x y) := by
    rw [hpoly]
    exact (measurableSet_orderedSimplex n x).prod (measurableSet_orderedSimplex n y)
  have hfin : volume (diagramCoordPolytope (n + 1) x y) ≠ ⊤ := by
    rw [hpoly, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top
      (isCompact_orderedSimplex n x).measure_lt_top.ne
      (isCompact_orderedSimplex n y).measure_lt_top.ne
  have hvol : volume.real (diagramCoordPolytope (n + 1) x y) =
      (x ^ n / (n.factorial : ℝ)) * (y ^ n / (n.factorial : ℝ)) := by
    rw [hpoly, Measure.volume_eq_prod, MeasureTheory.Measure.real, Measure.prod_prod,
      ENNReal.toReal_mul, ← MeasureTheory.Measure.real, ← MeasureTheory.Measure.real,
      volume_real_orderedSimplex n hx, volume_real_orderedSimplex n hy]
  have hint1 : IntegrableOn (fun uv : (Fin n → ℝ) × (Fin n → ℝ) ↦
      Real.exp (-z * polytopeDiagramArea (n := n + 1) x y uv.1 uv.2))
      (diagramCoordPolytope (n + 1) x y) volume := by
    have hcont : Continuous fun uv : (Fin n → ℝ) × (Fin n → ℝ) ↦
        Real.exp (-z * polytopeDiagramArea (n := n + 1) x y uv.1 uv.2) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_polytopeDiagramArea (n := n + 1) x y))
    rw [hpoly]
    exact hcont.continuousOn.integrableOn_compact
      ((isCompact_orderedSimplex n x).prod (isCompact_orderedSimplex n y))
  have hint2 : IntegrableOn (fun _ : (Fin n → ℝ) × (Fin n → ℝ) ↦ Real.exp (|z| * (x * y)))
      (diagramCoordPolytope (n + 1) x y) volume :=
    integrableOn_const (hs := hfin)
  calc
    sliceZVolume (n + 1) x y z
      ≤ ∫ _ in diagramCoordPolytope (n + 1) x y, Real.exp (|z| * (x * y)) := by
        refine setIntegral_mono_on hint1 hint2 hmeas fun uv huv ↦ ?_
        rw [Real.exp_le_exp]
        have hb := polytopeDiagramArea_bounds (m := n) hx hy huv
        calc
          -z * polytopeDiagramArea (n := n + 1) x y uv.1 uv.2
            ≤ |-z * polytopeDiagramArea (n := n + 1) x y uv.1 uv.2| := le_abs_self _
          _ = |z| * polytopeDiagramArea (n := n + 1) x y uv.1 uv.2 := by
              rw [abs_mul, abs_neg, abs_of_nonneg hb.1]
          _ ≤ |z| * (x * y) := mul_le_mul_of_nonneg_left hb.2 (abs_nonneg z)
    _ = Real.exp (|z| * (x * y)) *
          ((x ^ n / (n.factorial : ℝ)) * (y ^ n / (n.factorial : ℝ))) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm, hvol]

private lemma sliceZVolume_abs_le {n : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {z : ℝ} (hz : 0 ≤ z) :
    |sliceZVolume (n + 1) x y z| ≤ (x ^ n / (n.factorial : ℝ)) * (y ^ n / (n.factorial : ℝ)) := by
  have hpoly : diagramCoordPolytope (n + 1) x y = orderedSimplex n x ×ˢ orderedSimplex n y := rfl
  have hnonneg_int : 0 ≤ sliceZVolume (n + 1) x y z :=
    MeasureTheory.setIntegral_nonneg_of_ae
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [abs_of_nonneg hnonneg_int]
  have hmeas : MeasurableSet (diagramCoordPolytope (n + 1) x y) := by
    rw [hpoly]
    exact (measurableSet_orderedSimplex n x).prod (measurableSet_orderedSimplex n y)
  have hfin : volume (diagramCoordPolytope (n + 1) x y) ≠ ⊤ := by
    rw [hpoly, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top
      (isCompact_orderedSimplex n x).measure_lt_top.ne
      (isCompact_orderedSimplex n y).measure_lt_top.ne
  have hvol : volume.real (diagramCoordPolytope (n + 1) x y) =
      (x ^ n / (n.factorial : ℝ)) * (y ^ n / (n.factorial : ℝ)) := by
    rw [hpoly, Measure.volume_eq_prod, MeasureTheory.Measure.real, Measure.prod_prod,
      ENNReal.toReal_mul, ← MeasureTheory.Measure.real, ← MeasureTheory.Measure.real,
      volume_real_orderedSimplex n hx, volume_real_orderedSimplex n hy]
  rw [← hvol, sliceZVolume_eq_domainZVolume]
  exact domainZVolume_le_of_nonneg volume hmeas hfin
    (continuous_polytopeDiagramArea x y).measurable
    (fun uv huv ↦ (polytopeDiagramArea_bounds (m := n) hx hy huv).1) hz

private lemma summable_sliceZVolume_succ {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) :
    Summable (fun n : ℕ ↦ sliceZVolume (n + 1) x y z) := by
  have hb : HasSum (fun n : ℕ ↦
      (2 * Real.sqrt (x * y) / 2) ^ (2 * n + 0) /
        (((n.factorial * (n + 0).factorial : ℕ) : ℝ)))
      (Real.besselI 0 (2 * Real.sqrt (x * y))) := by
    simpa using Real.hasSum_besselI_natCast 0 (2 * Real.sqrt (x * y))
  have hb_summable : Summable (fun n : ℕ ↦
      (x ^ n / (n.factorial : ℝ)) * (y ^ n / (n.factorial : ℝ))) := by
    refine hb.summable.congr fun n ↦ ?_
    simp only [add_zero]
    have hsq : (2 * Real.sqrt (x * y) / 2) ^ (2 * n) = x ^ n * y ^ n := by
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), pow_mul,
        Real.sq_sqrt (mul_nonneg hx hy), mul_pow]
    rw [hsq, Nat.cast_mul, ← div_mul_div_comm]
  refine Summable.of_norm_bounded (hb_summable.mul_left (Real.exp (|z| * (x * y)))) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  exact sliceZVolume_abs_le_exp hx hy z

private noncomputable def zVolumeDoubleTerm (x y z : ℝ) (p : ℕ × ℕ) : ℝ :=
  (((p.2 + p.1 + 2 : ℕ) : ℝ) * (dCoeff (p.1 + 2) p.2 : ℝ) /
    (((p.2 + p.1 + 1).factorial : ℕ) : ℝ)) *
    (x * y) ^ (p.2 + p.1 + 1) * (-z) ^ p.2

private lemma zVolumeDoubleTerm_norm_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ)
    (m l : ℕ) :
    ‖zVolumeDoubleTerm x y z (m, l)‖ ≤
      ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((m + 2 : ℕ) : ℝ) *
        ((x * y * |z|) ^ l / (l.factorial : ℝ)) +
      ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        ((l : ℝ) * ((x * y * |z|) ^ l / (l.factorial : ℝ))) := by
  dsimp only [zVolumeDoubleTerm]
  have hfac_pos : (0 : ℝ) < (((l + m + 1).factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_neg,
    abs_of_nonneg (mul_nonneg hx hy),
    abs_of_pos (Nat.cast_pos.mpr (by omega : 0 < l + m + 2)),
    abs_of_pos hfac_pos]
  have hd_nonneg : 0 ≤ (dCoeff (m + 2) l : ℝ) := by
    exact_mod_cast (by
      rw [dCoeff_eq_sum_piAntidiag (by omega) l]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity : (0 : ℚ) ≤ dCoeff (m + 2) l)
  rw [abs_of_nonneg hd_nonneg]
  have hd_le : (dCoeff (m + 2) l : ℝ) ≤
      (1 / ((m + 2).factorial : ℝ)) * (((l + m + 1).choose (m + 1) : ℕ) : ℝ) := by
    have hq := dCoeff_le_choose (by omega : 1 ≤ m + 2) l
    have hm1 : l + (m + 2) - 1 = l + m + 1 := by omega
    have hm2 : m + 2 - 1 = m + 1 := by omega
    rw [hm1, hm2] at hq
    have hcast := Rat.cast_le (K := ℝ).mpr hq
    push_cast at hcast
    exact hcast
  have hfac_le : ((m + 1).factorial : ℝ) ≤ ((m + 2).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hd_le' : (dCoeff (m + 2) l : ℝ) ≤
      (1 / ((m + 1).factorial : ℝ)) * (((l + m + 1).choose (m + 1) : ℕ) : ℝ) :=
    hd_le.trans (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity) hfac_le) (by positivity))
  have hchoose : (((l + m + 1).choose (m + 1) : ℕ) : ℝ) *
      ((m + 1).factorial : ℝ) * (l.factorial : ℝ) =
      (((l + m + 1).factorial : ℕ) : ℝ) := by
    have hsub : l + m + 1 - (m + 1) = l := by omega
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ l + m + 1)
    rw [hsub] at h
    exact_mod_cast h
  have hone_le_fac : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos _)
  have hidx_p : l + m + 2 = m + l + 2 := by omega
  have hpow1 : (x * y) ^ (l + m + 1) = (x * y) ^ (m + 1) * (x * y) ^ l := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : (x * y * |z|) ^ l = (x * y) ^ l * |z| ^ l := mul_pow _ _ l
  have hchoose_ne : (((l + m + 1).choose (m + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  calc
    ((l + m + 2 : ℕ) : ℝ) * (dCoeff (m + 2) l : ℝ) /
        (((l + m + 1).factorial : ℕ) : ℝ) * (x * y) ^ (l + m + 1) * |z| ^ l
      ≤ ((l + m + 2 : ℕ) : ℝ) *
          ((1 / ((m + 1).factorial : ℝ)) * (((l + m + 1).choose (m + 1) : ℕ) : ℝ)) /
          (((l + m + 1).factorial : ℕ) : ℝ) * (x * y) ^ (l + m + 1) * |z| ^ l := by
        gcongr
    _ = (((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) / ((m + 1).factorial : ℝ)) *
          ((m + l + 2 : ℕ) : ℝ) * ((x * y * |z|) ^ l / (l.factorial : ℝ)) := by
        rw [← hchoose, hpow1, hpow2, hidx_p]
        have hcancel :
            ((m + l + 2 : ℕ) : ℝ) *
              ((1 / ((m + 1).factorial : ℝ)) * (((l + m + 1).choose (m + 1) : ℕ) : ℝ)) /
              ((((l + m + 1).choose (m + 1) : ℕ) : ℝ) *
                ((m + 1).factorial : ℝ) * (l.factorial : ℝ)) *
              ((x * y) ^ (m + 1) * (x * y) ^ l) * |z| ^ l =
            (((l + m + 1).choose (m + 1) : ℕ) : ℝ) *
              (((m + l + 2 : ℕ) : ℝ) * (x * y) ^ (m + 1) * ((x * y) ^ l * |z| ^ l)) /
            ((((l + m + 1).choose (m + 1) : ℕ) : ℝ) *
              (((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ) *
                (l.factorial : ℝ))) := by
          ring
        rw [hcancel, mul_div_mul_left _ _ hchoose_ne]
        ring
    _ ≤ ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          ((m + l + 2 : ℕ) : ℝ) * ((x * y * |z|) ^ l / (l.factorial : ℝ)) := by
        gcongr
        exact div_le_self (pow_nonneg (mul_nonneg hx hy) _) hone_le_fac
    _ = ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((m + 2 : ℕ) : ℝ) *
          ((x * y * |z|) ^ l / (l.factorial : ℝ)) +
        ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          ((l : ℝ) * ((x * y * |z|) ^ l / (l.factorial : ℝ))) := by
        push_cast
        ring

private lemma summable_double_zVolume {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) :
    Summable (zVolumeDoubleTerm x y z) := by
  refine Summable.of_norm ?_
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  have hsum1 : ∀ m : ℕ, Summable (fun l : ℕ ↦
      ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((m + 2 : ℕ) : ℝ) *
        ((x * y * |z|) ^ l / (l.factorial : ℝ))) := fun m ↦
    (Real.summable_pow_div_factorial _).mul_left _
  have hsum2 : ∀ m : ℕ, Summable (fun l : ℕ ↦
      ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        ((l : ℝ) * ((x * y * |z|) ^ l / (l.factorial : ℝ)))) := fun m ↦ by
    have hshift : Summable (fun l : ℕ ↦
        (x * y * |z|) * ((x * y * |z|) ^ l / (l.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial _).mul_left _
    refine Summable.mul_left _ ((summable_nat_add_iff 1).mp ?_)
    refine hshift.congr fun l ↦ ?_
    have hfac : (((l + 1).factorial : ℕ) : ℝ) = ((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ l
    rw [hfac, pow_succ']
    have hl1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  refine ⟨fun m ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (zVolumeDoubleTerm_norm_le hx hy z m) ((hsum1 m).add (hsum2 m)), ?_⟩
  have hexp_tsum : (∑' l : ℕ, (x * y * |z|) ^ l / (l.factorial : ℝ)) =
      Real.exp (x * y * |z|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (x * y * |z|)).tsum_eq
  have htsum_le : ∀ m : ℕ, (∑' l : ℕ, ‖zVolumeDoubleTerm x y z (m, l)‖) ≤
      (((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) +
        (x * y) * ((x * y) ^ m / (m.factorial : ℝ)) +
        (x * y * |z|) * ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ))) *
        Real.exp (x * y * |z|) := by
    intro m
    calc
      (∑' l : ℕ, ‖zVolumeDoubleTerm x y z (m, l)‖) ≤
          ∑' l : ℕ, (((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((m + 2 : ℕ) : ℝ) *
            ((x * y * |z|) ^ l / (l.factorial : ℝ)) +
          ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            ((l : ℝ) * ((x * y * |z|) ^ l / (l.factorial : ℝ)))) :=
        Summable.tsum_le_tsum (zVolumeDoubleTerm_norm_le hx hy z m)
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (zVolumeDoubleTerm_norm_le hx hy z m) ((hsum1 m).add (hsum2 m)))
          ((hsum1 m).add (hsum2 m))
      _ = (∑' l : ℕ, ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((m + 2 : ℕ) : ℝ) *
            ((x * y * |z|) ^ l / (l.factorial : ℝ))) +
          (∑' l : ℕ, ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            ((l : ℝ) * ((x * y * |z|) ^ l / (l.factorial : ℝ)))) :=
        Summable.tsum_add (hsum1 m) (hsum2 m)
      _ = (((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((m + 2 : ℕ) : ℝ)) *
            Real.exp (x * y * |z|) +
          ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            ((x * y * |z|) * Real.exp (x * y * |z|)) := by
        rw [tsum_mul_left, tsum_mul_left, hexp_tsum]
        congr 1
        have htsum_shift : (∑' l : ℕ, (l : ℝ) * ((x * y * |z|) ^ l / (l.factorial : ℝ))) =
            (x * y * |z|) * Real.exp (x * y * |z|) := by
          rw [Summable.tsum_eq_zero_add]
          · simp only [Nat.cast_zero, zero_mul, zero_add]
            have heq : (fun l : ℕ ↦ ((l + 1 : ℕ) : ℝ) *
                ((x * y * |z|) ^ (l + 1) / ((l + 1).factorial : ℝ))) =
                fun l : ℕ ↦ (x * y * |z|) * ((x * y * |z|) ^ l / (l.factorial : ℝ)) := by
              ext l
              have hfac : (((l + 1).factorial : ℕ) : ℝ) =
                  ((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ) := by
                exact_mod_cast Nat.factorial_succ l
              rw [hfac, pow_succ']
              have hl1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp
            rw [heq, tsum_mul_left, hexp_tsum]
          · have hshift : Summable (fun l : ℕ ↦
                (x * y * |z|) * ((x * y * |z|) ^ l / (l.factorial : ℝ))) :=
              (Real.summable_pow_div_factorial _).mul_left _
            refine (summable_nat_add_iff 1).mp (hshift.congr fun l ↦ ?_)
            have hfac : (((l + 1).factorial : ℕ) : ℝ) =
                ((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ) := by
              exact_mod_cast Nat.factorial_succ l
            rw [hfac, pow_succ']
            have hl1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp
        rw [htsum_shift]
      _ = (((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) +
            (x * y) * ((x * y) ^ m / (m.factorial : ℝ)) +
            (x * y * |z|) * ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ))) *
            Real.exp (x * y * |z|) := by
        have hfac : (((m + 1).factorial : ℕ) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ m
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hfac, pow_succ']
        push_cast
        field_simp
        ring
  have hdom_m : Summable (fun m : ℕ ↦
      (((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) +
        (x * y) * ((x * y) ^ m / (m.factorial : ℝ)) +
        (x * y * |z|) * ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ))) *
        Real.exp (x * y * |z|)) := by
    have hs1 : Summable (fun m : ℕ ↦ (x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial _)
    have hs2 : Summable (fun m : ℕ ↦ (x * y) * ((x * y) ^ m / (m.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial _).mul_left _
    have hs3 : Summable (fun m : ℕ ↦
        (x * y * |z|) * ((x * y) ^ (m + 1) / ((m + 1).factorial : ℝ))) :=
      hs1.mul_left _
    exact ((hs1.add hs2).add hs3).mul_right _
  exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) htsum_le hdom_m

private lemma sliceZVolume_add_two_eq_tsum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) (m : ℕ) :
    sliceZVolume (m + 2) x y z = ∑' l : ℕ, zVolumeDoubleTerm x y z (m, l) := by
  have hs := (hasSum_sliceZVolume (by omega : 2 ≤ m + 2) hx hy z).tsum_eq.symm
  rw [hs]
  refine tsum_congr fun l ↦ ?_
  dsimp only [zVolumeDoubleTerm]
  have hm1 : m + 2 - 1 = m + 1 := by omega
  have hm2 : l + (m + 2) - 1 = l + m + 1 := by omega
  have hm3 : l + (m + 2) = l + m + 2 := by omega
  have hpow1 : x ^ (m + 1) * y ^ (m + 1) = (x * y) ^ (m + 1) := (mul_pow x y (m + 1)).symm
  have hpow2 : (-x * y * z) ^ l = (x * y) ^ l * (-z) ^ l := by
    rw [show -x * y * z = x * y * (-z) by ring, mul_pow]
  rw [hm1, hm2, hm3, hpow1, hpow2, show l + m + 1 = (m + 1) + l by omega, pow_add]
  ring

private lemma hasSum_double_zVolume {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) :
    HasSum (zVolumeDoubleTerm x y z) (totalZVolume x y z - Real.exp (-x * y * z)) := by
  have hsplit := (summable_sliceZVolume_succ hx hy z).tsum_eq_zero_add
  have htot : totalZVolume x y z =
      Real.exp (-x * y * z) + ∑' p : ℕ × ℕ, zVolumeDoubleTerm x y z p := by
    rw [totalZVolume, hsplit, zero_add, sliceZVolume_one]
    congr 1
    simp_rw [sliceZVolume_add_two_eq_tsum hx hy z]
    exact (summable_double_zVolume hx hy z).tsum_prod.symm
  rw [htot, add_sub_cancel_left]
  exact (summable_double_zVolume hx hy z).hasSum

/-- Antidiagonal power-series expansion of the total $z$-volume for $x, y \ge 0$ and
$z \in \mathbb{R}$: $\mathrm{vol}_z(\mathrm{D}(x, y)) = e^{-xyz} + \sum_{k=0}^\infty (k + 1)
\left(\sum_{l=0}^{k-1} d_{k - l + 1, l} (-z)^l\right) \frac{(xy)^k}{k!}$. -/
theorem totalZVolume_eq_tsum_antidiag {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) :
    totalZVolume x y z =
      Real.exp (-x * y * z) +
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) *
          (∑ l ∈ Finset.range k, (dCoeff (k - l + 1) l : ℝ) * (-z) ^ l) *
          (x * y) ^ k / (k.factorial : ℝ) := by
  have hsum := (hasSum_double_zVolume hx hy z).tsum_eq
  rw [← sub_add_cancel (totalZVolume x y z) (Real.exp (-x * y * z)), ← hsum, add_comm]
  congr 1
  let antiEquiv : (k : ℕ) × Fin k ≃ ℕ × ℕ :=
    { toFun := fun p ↦ (p.1 - 1 - p.2.val, p.2.val)
      invFun := fun q ↦ ⟨q.1 + q.2 + 1, ⟨q.2, by omega⟩⟩
      left_inv := fun ⟨k, ⟨l, hl⟩⟩ ↦
        Sigma.ext (by dsimp; omega) ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
      right_inv := fun ⟨m, l⟩ ↦ Prod.ext (by dsimp; omega) rfl }
  have hcomp_sum : Summable (zVolumeDoubleTerm x y z ∘ antiEquiv) :=
    antiEquiv.summable_iff.mpr (summable_double_zVolume hx hy z)
  rw [← antiEquiv.tsum_eq]
  change ∑' p, (zVolumeDoubleTerm x y z ∘ antiEquiv) p = _
  rw [hcomp_sum.tsum_sigma' fun b ↦ hcomp_sum.comp_injective sigma_mk_injective]
  refine tsum_congr fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k =>
    rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [Function.comp_apply, antiEquiv, Equiv.coe_fn_mk, zVolumeDoubleTerm]
    have hk1 : k + 1 - 1 - l.val + 2 = k + 1 - l.val + 1 := by omega
    have hk2 : l.val + (k + 1 - 1 - l.val) + 2 = k + 1 + 1 := by omega
    have hk3 : l.val + (k + 1 - 1 - l.val) + 1 = k + 1 := by omega
    rw [hk1, hk2, hk3]
    ring

private lemma zVolumeDoubleTerm_eq_descFactorial (x y z : ℝ) (m l : ℕ) :
    zVolumeDoubleTerm x y z (m, l) =
      (((l + (m + 1) + 1 : ℕ) : ℝ) * (dCoeff ((m + 1) + 1) l : ℝ) * (x * y) ^ ((m + 1) + l) /
        (((l + (m + 1)).descFactorial (m + 1) : ℕ) : ℝ)) *
        (-z) ^ l / (l.factorial : ℝ) := by
  dsimp only [zVolumeDoubleTerm]
  have hdesc :
      l.factorial * (l + (m + 1)).descFactorial (m + 1) = (l + m + 1).factorial := by
    have h := Nat.factorial_mul_descFactorial (by omega : m + 1 ≤ l + (m + 1))
    rwa [Nat.add_sub_cancel, show l + (m + 1) = l + m + 1 by omega] at h
  have hfac_l : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hdesc_ne : (((l + (m + 1)).descFactorial (m + 1) : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < (l + (m + 1)).descFactorial (m + 1) := by
      by_contra h0
      have h0' : (l + (m + 1)).descFactorial (m + 1) = 0 := by omega
      rw [h0', mul_zero] at hdesc
      exact Nat.factorial_ne_zero _ hdesc.symm
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hcast_desc :
      (l.factorial : ℝ) * (((l + (m + 1)).descFactorial (m + 1) : ℕ) : ℝ) =
        (((l + m + 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast hdesc
  rw [show m + 1 + 1 = m + 2 by omega, show l + (m + 1) + 1 = l + m + 2 by omega,
    show (m + 1) + l = l + m + 1 by omega, ← hcast_desc]
  field_simp

/-- Exponential generating function in $-z$ for the total $z$-volume when $x, y \ge 0$ and
$z \in \mathbb{R}$: $\mathrm{vol}_z(\mathrm{D}(x, y)) = e^{-xyz} + \sum_{l=0}^\infty
\left(\sum_{n=1}^\infty \frac{(l + n + 1)\, d_{n+1, l}\, (xy)^{n + l}}{(l + n)_{(n)}}\right)
\frac{(-z)^l}{l!}$. -/
theorem totalZVolume_eq_tsum_egf_z {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) :
    totalZVolume x y z =
      Real.exp (-x * y * z) +
        ∑' l : ℕ,
          (∑' n : ℕ, if 1 ≤ n then
            ((l + n + 1 : ℕ) : ℝ) * (dCoeff (n + 1) l : ℝ) * (x * y) ^ (n + l) /
              (((l + n).descFactorial n : ℕ) : ℝ)
            else 0) *
          (-z) ^ l / (l.factorial : ℝ) := by
  have hsum := (hasSum_double_zVolume hx hy z).tsum_eq
  rw [← sub_add_cancel (totalZVolume x y z) (Real.exp (-x * y * z)), ← hsum, add_comm]
  congr 1
  have hprod_sum : Summable (zVolumeDoubleTerm x y z ∘ Equiv.prodComm ℕ ℕ) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr (summable_double_zVolume hx hy z)
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  change ∑' p : ℕ × ℕ, (zVolumeDoubleTerm x y z ∘ Equiv.prodComm ℕ ℕ) p = _
  rw [hprod_sum.tsum_prod]
  refine tsum_congr fun l ↦ ?_
  dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
  let f : ℕ → ℝ := fun n ↦
    if 1 ≤ n then
      ((l + n + 1 : ℕ) : ℝ) * (dCoeff (n + 1) l : ℝ) * (x * y) ^ (n + l) /
        (((l + n).descFactorial n : ℕ) : ℝ)
    else 0
  have hsum_neg1 : Summable (fun m : ℕ ↦ zVolumeDoubleTerm x y (-1) (m, l)) :=
    (summable_double_zVolume hx hy (-1)).comp_injective (fun a b hab ↦ (Prod.mk.inj hab).1)
  have hf_succ_sum : Summable (fun m : ℕ ↦ f (m + 1)) := by
    have hmul := hsum_neg1.mul_left (l.factorial : ℝ)
    refine hmul.congr fun m ↦ ?_
    rw [zVolumeDoubleTerm_eq_descFactorial]
    dsimp only [f]
    simp only [Nat.le_add_left, ↓reduceIte, neg_neg, one_pow, mul_one]
    have hfac_l : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    field_simp
  have hf_tsum : (∑' n : ℕ, f n) = ∑' m : ℕ, f (m + 1) := by
    rw [((summable_nat_add_iff 1).mp hf_succ_sum).tsum_eq_zero_add]
    simp [f]
  have hterm : ∀ m : ℕ,
      zVolumeDoubleTerm x y z (m, l) = f (m + 1) * (-z) ^ l / (l.factorial : ℝ) := by
    intro m
    rw [zVolumeDoubleTerm_eq_descFactorial]
    dsimp only [f]
    simp
  simp_rw [hterm, tsum_div_const, tsum_mul_right]
  rw [hf_tsum]

/-- Bessel upper bound for $x, y, z \ge 0$: $\mathrm{vol}_z(\mathrm{D}(x, y)) \le
I_0(2\sqrt{xy})$. -/
theorem totalZVolume_le_besselI_zero {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    totalZVolume x y z ≤ Real.besselI 0 (2 * Real.sqrt (x * y)) := by
  have hb : HasSum (fun n : ℕ ↦
      (2 * Real.sqrt (x * y) / 2) ^ (2 * n + 0) /
        (((n.factorial * (n + 0).factorial : ℕ) : ℝ)))
      (Real.besselI 0 (2 * Real.sqrt (x * y))) := by
    simpa using Real.hasSum_besselI_natCast 0 (2 * Real.sqrt (x * y))
  have hb_congr : HasSum (fun n : ℕ ↦ (x ^ n / (n.factorial : ℝ)) * (y ^ n / (n.factorial : ℝ)))
      (Real.besselI 0 (2 * Real.sqrt (x * y))) := by
    refine hb.congr_fun fun n ↦ ?_
    simp only [add_zero]
    have hsq : (2 * Real.sqrt (x * y) / 2) ^ (2 * n) = x ^ n * y ^ n := by
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), pow_mul,
        Real.sq_sqrt (mul_nonneg hx hy), mul_pow]
    rw [hsq, Nat.cast_mul, ← div_mul_div_comm]
  rw [totalZVolume, ← hb_congr.tsum_eq]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ hb_congr.summable
  · exact (le_abs_self _).trans (sliceZVolume_abs_le hx hy hz)
  · refine Summable.of_nonneg_of_le (fun n ↦
      MeasureTheory.setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦
        (Real.exp_pos _).le)) (fun n ↦ (le_abs_self _).trans (sliceZVolume_abs_le hx hy hz))
      hb_congr.summable

/-- Diagonal specialization of the Bessel upper bound:
$\mathrm{vol}_z(\mathrm{D}(x / 2, x / 2)) \le I_0(x)$ for $x, z \ge 0$. -/
theorem totalZVolume_half_le_besselI_zero {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    totalZVolume (x / 2) (x / 2) z ≤ Real.besselI 0 x := by
  have h := totalZVolume_le_besselI_zero (div_nonneg hx (by norm_num : (0 : ℝ) ≤ 2))
    (div_nonneg hx (by norm_num : (0 : ℝ) ≤ 2)) hz
  have hsq : 2 * Real.sqrt ((x / 2) * (x / 2)) = x := by
    rw [← sq, Real.sqrt_sq (div_nonneg hx (by norm_num : (0 : ℝ) ≤ 2))]
    ring
  rwa [hsq] at h

/-! ### Example 7 Recursion Counterexample Witness -/

/-- Recursion counterexample for $U_{k+1, n}$: for $k = 1$ and $n = 4$, $U_{2, 4} = 6$, whereas
the naive sum with $T_{1, i}$ gives
$\sum_{i=2}^3 (4 - i) T_{1, i} = 2 \cdot 1 + 1 \cdot 3 = 5 \ne 6$. -/
theorem erratum_example7_recursion_counterexample :
    discreteU 2 4 ≠ ∑ i ∈ Finset.Icc 2 3, (4 - i) * discreteT 1 i := by
  decide

end Papers.arxiv_2507_14460
