module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hulse, "Unique Bernoulli Gibbs states
   and g -measures", arXiv:2504.15750, https://arxiv.org/abs/2504.15750, DOI:
   https://doi.org/10.1017/etds.2026.10330. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15750.Specification
public import PaperLib.Dynamics.Ergodic.GMeasure
public import PaperLib.Dynamics.Ergodic.GMeasureExistence

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Monoid

/-!
# Equivalence of Gibbs States and `g`-Chains

Bridges between paper-local configuration-space definitions and `ProbabilityTheory`, the limiting
transition function `Specification.gLimit`, Proposition 4.1 (`prop_g`) establishing that a
continuous limiting transition function `gV` yields a positive continuous `g`-function whose
`g`-chains coincide with the Gibbs states of `V`, Keane's existence remark
(`exists_isGMeasure_paper`), and Theorem 4.4 (`thm_c`) together with its lacunary base-invariance
remark (`thm_c_lacunary_iff`).

## Main declarations (`Papers.arxiv_2504_15750.*`)

- `agreeOn_eq_configAgreeOn`, `ratioInf_eq_configRatioInf`, `eratioInf_eq_configERatioInf`,
  `eratioSup_eq_configERatioSup`, `ratioSup_eq_configRatioSup`: bridges to `ProbabilityTheory`.
- `Specification.gLimit`, `Specification.gLimit_def`, `Specification.gLimit_eq_of_tendsto`:
  limiting one-sided transition function associated with a specification on `ℤ → S`.
- `prop_g`: Proposition 4.1 — positivity, continuity, `g`-function structure, and exact
  equivalence between Gibbs states of `V` and `gV`-chains.
- `thm_c`, `thm_c_lacunary_iff`: Theorem 4.4 (conditional on `HulseGChainBernoulliHypothesis`) and
  its base-invariance remark for lacunary geometric block sums.
- `exists_isGMeasure_paper`: Keane's existence remark for continuous `g`-functions.

## Source correspondence

In `main.tex` (Section 4):
- Lines 924–925: `exists_isGMeasure_paper`.
- Lines 927–1001: `Specification.gLimit`, `prop_g`.
- Lines 1188–1197: `thm_c`.
- Lines 1199–1200: `thm_c_lacunary_iff`.
-/

public section

universe u

namespace Papers.arxiv_2504_15750

open MeasureTheory hiding cylinder
open ProbabilityTheory SymbolicDynamics.FullShift Set Filter Topology
open scoped ENNReal Topology

/-! ### Bridges to `ProbabilityTheory` and limiting `g`-function -/

section Bridges

variable {I S : Type*}

/-- Bridge identifying `agreeOn` with `ProbabilityTheory.configAgreeOn`. -/
theorem agreeOn_eq_configAgreeOn (Λ : Set I) (x y : I → S) :
    agreeOn Λ x y = configAgreeOn Λ x y := rfl

/-- Bridge identifying `ratioInf` with `ProbabilityTheory.configRatioInf`. -/
theorem ratioInf_eq_configRatioInf (Λ : Set I) (f : (I → S) → ℝ) :
    ratioInf Λ f = configRatioInf Λ f := rfl

/-- Bridge identifying `eratioInf` with `ProbabilityTheory.configERatioInf`. -/
theorem eratioInf_eq_configERatioInf (Λ : Set I) (f : (I → S) → ℝ) :
    eratioInf Λ f = configERatioInf Λ f := rfl

/-- Bridge identifying `eratioSup` with `ProbabilityTheory.configERatioSup`. -/
theorem eratioSup_eq_configERatioSup (Λ : Set I) (f : (I → S) → ℝ) :
    eratioSup Λ f = configERatioSup Λ f := rfl

/-- Bridge identifying `ratioSup` with `ProbabilityTheory.configRatioSup`. -/
theorem ratioSup_eq_configRatioSup (Λ : Set I) (f : (I → S) → ℝ) :
    ratioSup Λ f = configRatioSup Λ f := rfl

/-- Limiting one-sided conditional probability
$g_{\mathcal{V}}(x) = \lim_{n \to \infty} \pi^{\mathcal{V}}_{[0,n]}([x]_{\{0\}} \mid x)$. -/
noncomputable def Specification.gLimit {S : Type*} [Fintype S] [MeasurableSpace S]
    (V : Specification ℤ S) (x : ℤ → S) : ℝ :=
  limUnder atTop fun n : ℕ ↦
    V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x

/-- Definitional unfolding of `Specification.gLimit`. -/
theorem Specification.gLimit_def {S : Type*} [Fintype S] [MeasurableSpace S]
    (V : Specification ℤ S) (x : ℤ → S) :
    V.gLimit x = limUnder atTop fun n : ℕ ↦
      V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x := by rfl

/-- Evaluation of `Specification.gLimit` when the finite-volume probabilities converge. -/
theorem Specification.gLimit_eq_of_tendsto {S : Type*} [Fintype S] [MeasurableSpace S]
    (V : Specification ℤ S) {x : ℤ → S} {r : ℝ}
    (h : Tendsto (fun n : ℕ ↦
      V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x) atTop (𝓝 r)) :
    V.gLimit x = r := by rw [Specification.gLimit_def]; exact h.limUnder_eq

end Bridges

/-! ### Private helpers for Proposition 4.1 -/

section PropGHelpers

private lemma map_addLeft_Icc (i a b : ℤ) :
    (Finset.Icc a b).map (Equiv.addLeft i).toEmbedding = Finset.Icc (i + a) (i + b) := by
  ext j; simp only [Finset.mem_map, Finset.mem_Icc, Equiv.coe_toEmbedding, Equiv.coe_addLeft]
  exact ⟨fun ⟨_, ⟨h1, h2⟩, h3⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨j - i, ⟨by omega, by omega⟩, by omega⟩⟩

private lemma map_addLeft_singleton (i a : ℤ) :
    ({a} : Finset ℤ).map (Equiv.addLeft i).toEmbedding = {i + a} := by
  ext j; simp only [Finset.mem_map, Finset.mem_singleton, Equiv.coe_toEmbedding, Equiv.coe_addLeft]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ by subst h1; exact h2.symm, fun h ↦ ⟨a, rfl, h.symm⟩⟩

private lemma cylinder_singleton_eq {S : Type*} (n : ℤ) (z : ℤ → S) :
    cylinder ({n} : Finset ℤ) z = cylinder ({n} : Finset ℤ) (fun _ ↦ z n) := by
  ext y; simp [SymbolicDynamics.FullShift.mem_cylinder]

private lemma sumOutside_mul_indicator_cylinder {S : Type*} [Fintype S]
    {K Λ : Finset ℤ} (hKΛ : K ⊆ Λ) (x : ℤ → S) (f : (ℤ → S) → ℝ) :
    sumOutside Λ x (fun y ↦ f y * (cylinder K x).indicator (1 : (ℤ → S) → ℝ) y) =
      sumOutside (Λ \ K) x f := by
  rw [sumOutside_subset_eq Finset.sdiff_subset x, Finset.sdiff_sdiff_eq_self hKΛ,
    sumOutside_eq_sum_patch, Finset.sum_eq_single (K.restrict x)]
  · rw [patch_restrict, sumOutside_eq_sum_patch, sumOutside_eq_sum_patch]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    have hmem : patch (Λ \ K) x η ∈ cylinder K x := SymbolicDynamics.FullShift.mem_cylinder.mpr
      fun i hi ↦ patch_of_notMem fun h ↦ (Finset.mem_sdiff.mp h).2 hi
    simp [hmem]
  · intro ζ _ hne; rw [sumOutside_eq_sum_patch]
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    have hnot : patch (Λ \ K) (patch K x ζ) η ∉ cylinder K x := fun hmem ↦ hne <| funext fun i ↦ by
      have h1 := SymbolicDynamics.FullShift.mem_cylinder.mp hmem i.1 i.2
      rw [patch_of_notMem fun h ↦ (Finset.mem_sdiff.mp h).2 i.2, patch_of_mem i.2] at h1
      simpa [Finset.restrict_def] using h1
    simp [hnot]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

section PiSetHelpers

variable {S : Type*} [Fintype S] [MeasurableSpace S] (V : Specification ℤ S)

private lemma piSet_nonneg (Λ : Finset ℤ) (E : Set (ℤ → S)) (x : ℤ → S) : 0 ≤ V.piSet Λ E x := by
  rw [V.piSet_apply, V.piEval_apply]
  exact sumOutside_nonneg Λ x fun y ↦
    mul_nonneg (V.nonneg Λ y) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)

private lemma piSet_le_one {Λ : Finset ℤ} (hΛ : Λ.Nonempty) (E : Set (ℤ → S)) (x : ℤ → S) :
    V.piSet Λ E x ≤ 1 := by
  rw [V.piSet_apply, V.piEval_apply]
  refine (sumOutside_mono Λ x fun y ↦ ?_).trans_eq (V.sum_eq_one Λ x hΛ)
  by_cases hy : y ∈ E <;> simp [hy, V.nonneg Λ y]

private lemma piSet_eq_of_agreeOn_compl {Λ : Finset ℤ} (E : Set (ℤ → S)) {x y : ℤ → S}
    (hxy : agreeOn ((Λ : Set ℤ)ᶜ) x y) : V.piSet Λ E x = V.piSet Λ E y := by
  rw [V.piSet_apply, V.piEval_apply, V.piSet_apply, V.piEval_apply]
  exact sumOutside_eq_of_agreeOn_compl hxy _

private lemma piSet_cylinder_eq_sumOutside_sdiff {K Λ : Finset ℤ} (hKΛ : K ⊆ Λ) (x : ℤ → S) :
    V.piSet Λ (cylinder K x) x = sumOutside (Λ \ K) x (V.phi Λ) := by
  rw [V.piSet_apply, V.piEval_apply]; exact sumOutside_mul_indicator_cylinder hKΛ x (V.phi Λ)

private lemma piSet_shift_cylinder (hshift : V.IsShiftInvariant)
    (i : ℤ) {Λ : Finset ℤ} (hΛ : Λ.Nonempty) (K : Finset ℤ) (z x : ℤ → S) :
    V.piSet (Λ.map (Equiv.addLeft i).toEmbedding)
        (cylinder (K.map (Equiv.addLeft i).toEmbedding) z) x =
      V.piSet Λ (cylinder K (shift i z)) (shift i x) := by
  let Λ' := Λ.map (Equiv.addLeft i).toEmbedding
  let K' := K.map (Equiv.addLeft i).toEmbedding
  change V.piSet Λ' (cylinder K' z) x = _
  rw [V.piSet_apply, V.piEval_apply, V.piSet_apply, V.piEval_apply,
    sumOutside_eq_sum_patch, sumOutside_eq_sum_patch]
  let e : (Λ' → S) ≃ (Λ → S) :=
    { toFun := fun η k ↦ η ⟨i + k.1, Finset.mem_map.mpr ⟨k.1, k.2, rfl⟩⟩
      invFun := fun ζ k ↦ ζ ⟨k.1 - i, by
        obtain ⟨a, ha, hka⟩ := Finset.mem_map.mp k.2
        exact (show a = k.1 - i by have : i + a = k.1 := hka; omega) ▸ ha⟩
      left_inv := fun η ↦ funext fun ⟨k, hk⟩ ↦ congrArg η (Subtype.ext (by dsimp; omega))
      right_inv := fun ζ ↦ funext fun ⟨k, hk⟩ ↦ congrArg ζ (Subtype.ext (by dsimp; omega)) }
  refine Fintype.sum_equiv e _ _ fun η ↦ ?_
  have hsh : shift i (patch Λ' x η) = patch Λ (shift i x) (e η) := by
    ext k; simp only [SymbolicDynamics.FullShift.shift_apply]
    by_cases hk : k ∈ Λ
    · rw [patch_of_mem (Finset.mem_map.mpr ⟨k, hk, rfl⟩ : i + k ∈ Λ'), patch_of_mem hk]; rfl
    · have hk' : i + k ∉ Λ' := fun h ↦ by
        obtain ⟨a, ha, hka⟩ := Finset.mem_map.mp h
        exact hk ((show a = k by have : i + a = i + k := hka; omega) ▸ ha)
      rw [patch_of_notMem hk', patch_of_notMem hk, SymbolicDynamics.FullShift.shift_apply]
  have hphi : V.phi Λ' (patch Λ' x η) = V.phi Λ (patch Λ (shift i x) (e η)) := by
    rw [← hsh]; exact (V.isShiftInvariant_iff).mp hshift i Λ (patch Λ' x η) hΛ
  have hmem : patch Λ' x η ∈ cylinder K' z ↔
      patch Λ (shift i x) (e η) ∈ cylinder K (shift i z) := by
    rw [← hsh]
    simp only [SymbolicDynamics.FullShift.mem_cylinder, K', Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.coe_addLeft, SymbolicDynamics.FullShift.shift_apply]
    exact ⟨fun h k hk ↦ h (i + k) ⟨k, hk, rfl⟩, fun h _ ⟨k, hk, hk'⟩ ↦ hk' ▸ h k hk⟩
  rw [hphi]
  by_cases hc : patch Λ' x η ∈ cylinder K' z
  · simp [hc, hmem.mp hc]
  · simp [hc, show patch Λ (shift i x) (e η) ∉ cylinder K (shift i z) from fun h ↦ hc (hmem.mpr h)]

private lemma piSet_Icc_shift (hshift : V.IsShiftInvariant) (i : ℤ) (k : ℕ) (z x : ℤ → S) :
    V.piSet (Finset.Icc i (i + (k : ℤ))) (cylinder ({i} : Finset ℤ) z) x =
      V.piSet (Finset.Icc (0 : ℤ) (k : ℤ)) (cylinder ({0} : Finset ℤ) (shift i z)) (shift i x) := by
  have h := piSet_shift_cylinder V hshift i (Λ := Finset.Icc (0 : ℤ) (k : ℤ))
    ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ {0} z x
  rwa [map_addLeft_Icc, add_zero, map_addLeft_singleton, add_zero] at h

private lemma piSet_Icc_step {n m k : ℤ} (hnm : n < m) (hmk : m ≤ k) (x : ℤ → S) :
    V.piSet (Finset.Icc n k) (cylinder (Finset.Icc n m) x) x =
      V.piSet (Finset.Icc n k) (cylinder ({n} : Finset ℤ) x) x *
        V.piSet (Finset.Icc (n + 1) k) (cylinder (Finset.Icc (n + 1) m) x) x := by
  have hsub1 : Finset.Icc n m ⊆ Finset.Icc n k := fun _ h ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2.trans hmk⟩
  have hsub2 : Finset.Icc (n + 1) m ⊆ Finset.Icc (n + 1) k := fun _ h ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2.trans hmk⟩
  have hsub3 : ({n} : Finset ℤ) ⊆ Finset.Icc n k :=
    Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hs1 : Finset.Icc n k \ Finset.Icc n m = Finset.Icc (m + 1) k := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
  have hs2 : Finset.Icc (n + 1) k \ Finset.Icc (n + 1) m = Finset.Icc (m + 1) k := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
  have hs3 : Finset.Icc n k \ {n} = Finset.Icc (n + 1) k := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [piSet_cylinder_eq_sumOutside_sdiff V hsub1, hs1,
    piSet_cylinder_eq_sumOutside_sdiff V hsub2, hs2,
    piSet_cylinder_eq_sumOutside_sdiff V hsub3, hs3]
  have hK : (Finset.Icc (n + 1) k).Nonempty := ⟨m, Finset.mem_Icc.mpr ⟨by omega, hmk⟩⟩
  have hKΛ : Finset.Icc (n + 1) k ⊆ Finset.Icc n k := fun _ h ↦
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h).1; omega, (Finset.mem_Icc.mp h).2⟩
  rw [sumOutside_eq_sum_patch (Λ := Finset.Icc (m + 1) k),
    sumOutside_eq_sum_patch (Λ := Finset.Icc (m + 1) k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [V.consistent hK hKΛ (patch (Finset.Icc (m + 1) k) x ζ), mul_comm]
  congr 1
  refine sumOutside_eq_of_agreeOn_compl (agreeOn_mono (Set.compl_subset_compl.mpr fun i hi ↦ by
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi ⊢; omega)
    (agreeOn_patch_compl (Finset.Icc (m + 1) k) x ζ)) _

private lemma prod_piSet_Icc_eq (d : ℕ) :
    ∀ (n k : ℤ), n + (d : ℤ) ≤ k → ∀ x : ℤ → S,
      ∏ i ∈ Finset.Icc n (n + (d : ℤ)), V.piSet (Finset.Icc i k) (cylinder ({i} : Finset ℤ) x) x =
        V.piSet (Finset.Icc n k) (cylinder (Finset.Icc n (n + (d : ℤ))) x) x := by
  induction d with
  | zero => intro n k _ x; simp
  | succ d ih =>
      intro n k hnk x
      have hIcc : Finset.Icc n (n + ((d + 1 : ℕ) : ℤ)) =
          insert n (Finset.Icc (n + 1) ((n + 1) + (d : ℤ))) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      conv_lhs => rw [hIcc]
      rw [Finset.prod_insert (by simp), ih (n + 1) k (by omega) x,
        show (n + 1) + (d : ℤ) = n + ((d + 1 : ℕ) : ℤ) by omega]
      exact (piSet_Icc_step V (by omega : n < n + ((d + 1 : ℕ) : ℤ)) hnk x).symm

private lemma piSet_Icc_lower_bound [Nonempty S] [TopologicalSpace S]
    (hcont : V.IsContinuous) (hpos : V.IsPositive) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (x : ℤ → S),
      c ≤ V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x := by
  obtain ⟨xmin, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    ((V.isContinuous_iff).mp hcont {0} (Finset.singleton_nonempty 0)).continuousOn
  refine ⟨V.phi {0} xmin, (V.isPositive_iff).mp hpos {0} xmin (Finset.singleton_nonempty 0),
    fun n x ↦ ?_⟩
  let Λ : Finset ℤ := Finset.Icc (0 : ℤ) (n : ℤ)
  have h0Λ : ({0} : Finset ℤ) ⊆ Λ :=
    Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rw [piSet_cylinder_eq_sumOutside_sdiff V h0Λ x]
  calc V.phi {0} xmin
      = V.phi {0} xmin * sumOutside Λ x (V.phi Λ) := by
        rw [V.sum_eq_one Λ x ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, mul_one]
    _ = sumOutside (Λ \ {0}) x (fun y ↦ V.phi {0} xmin * sumOutside {0} y (V.phi Λ)) := by
        rw [sumOutside_subset_eq h0Λ x (V.phi Λ), sumOutside_mul_left]
    _ ≤ sumOutside (Λ \ {0}) x (fun y ↦ V.phi {0} y * sumOutside {0} y (V.phi Λ)) :=
        sumOutside_mono _ _ fun y ↦ mul_le_mul_of_nonneg_right (hmin (Set.mem_univ y))
          (sumOutside_nonneg {0} y (V.nonneg Λ))
    _ = sumOutside (Λ \ {0}) x (V.phi Λ) := by
        rw [sumOutside_eq_sum_patch, sumOutside_eq_sum_patch]
        exact Finset.sum_congr rfl fun _ _ ↦ (V.consistent (Finset.singleton_nonempty 0) h0Λ _).symm

end PiSetHelpers

private lemma integral_volKernel_indicator_inter_aux {S : Type*} [Fintype S] [MeasurableSpace S]
    (V : Specification ℤ S) {Λ : Finset ℤ} (hΛ : Λ.Nonempty)
    {C B : Set (ℤ → S)} (hC : MeasurableSet C) (hB : MeasurableSet[cylinderEvents (Λᶜ : Set ℤ)] B)
    (x : ℤ → S) :
    ∫ y, (C ∩ B).indicator (1 : (ℤ → S) → ℝ) (spliceConfig Λ y x) ∂(V.volKernel Λ x) =
      B.indicator (V.piSet Λ C) x := by
  have hB_pi : MeasurableSet B := cylinderEvents_le_pi B hB
  rw [V.integral_volKernel_of_nonempty hΛ x (g := (C ∩ B).indicator (1 : (ℤ → S) → ℝ))
    (measurable_const.indicator (hC.inter hB_pi)), V.piEval_apply, sumOutside_eq_sum_patch]
  have hsplit : (∑ ζ : Λ → S, V.phi Λ (patch Λ x ζ) * (C ∩ B).indicator 1 (patch Λ x ζ)) =
      ∑ ζ : Λ → S, B.indicator (1 : (ℤ → S) → ℝ) x *
        (V.phi Λ (patch Λ x ζ) * C.indicator 1 (patch Λ x ζ)) := Finset.sum_congr rfl fun ζ _ ↦ by
    have hBy := eq_of_measurable_cylinderEvents_of_agreeOn (f := B.indicator (1 : (ℤ → S) → ℝ))
      (measurable_const.indicator hB) (agreeOn_patch_compl Λ x ζ)
    by_cases hxB : x ∈ B <;> by_cases hyC : patch Λ x ζ ∈ C
    · have hyB : patch Λ x ζ ∈ B := by by_contra hn; simp [hxB, hn] at hBy
      simp [hxB, hyC, hyB]
    · simp [hxB, hyC]
    · have hyB : patch Λ x ζ ∉ B := fun hn ↦ by simp [hxB, hn] at hBy
      simp [hxB, hyC, hyB]
    · simp [hxB, hyC]
  rw [hsplit, ← Finset.mul_sum]
  by_cases hxB : x ∈ B <;> simp [hxB, V.piSet_apply, V.piEval_apply, sumOutside_eq_sum_patch]

private def finsetPiFamily' (S : Type*) (Δ : Set ℤ) : Set (Set (ℤ → S)) :=
  {A | ∃ (F : Finset ℤ) (t : ℤ → Set S), (F : Set ℤ) ⊆ Δ ∧ A = (F : Set ℤ).pi t}

private lemma isPiSystem_finsetPiFamily' (S : Type*) (Δ : Set ℤ) :
    IsPiSystem (finsetPiFamily' S Δ) := by
  classical
  rintro _ ⟨F₁, t₁, hF₁, rfl⟩ _ ⟨F₂, t₂, hF₂, rfl⟩ _
  refine ⟨F₁ ∪ F₂, fun i ↦ (if i ∈ F₁ then t₁ i else Set.univ) ∩
    (if i ∈ F₂ then t₂ i else Set.univ), fun i hi ↦
      (Finset.mem_union.mp hi).elim (fun h ↦ hF₁ h) (fun h ↦ hF₂ h), Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
  refine ⟨fun ⟨h1, h2⟩ i hi ↦ hi.elim (fun h ↦ by by_cases h' : i ∈ F₂ <;> simp [h, h', h1 i h, h2])
    (fun h ↦ by by_cases h' : i ∈ F₁ <;> simp [h', h, h1, h2 i h]),
    fun h ↦ ⟨fun i hi ↦ by simpa [hi] using (h i (Or.inl hi)).1,
      fun i hi ↦ by simpa [hi] using (h i (Or.inr hi)).2⟩⟩

private lemma cylinderEvents_eq_generateFrom_finsetPi' {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Δ : Set ℤ) :
    cylinderEvents (X := fun _ : ℤ ↦ S) Δ =
      MeasurableSpace.generateFrom (finsetPiFamily' S Δ) := by
  apply le_antisymm
  · refine iSup₂_le fun i hi _ hA ↦ ?_
    rcases hA with ⟨B, -, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨{i}, fun _ ↦ B, fun _ hj ↦ by simpa [Finset.mem_singleton.mp hj] using hi, by ext; simp⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨F, t, hF, rfl⟩
    rw [show (F : Set ℤ).pi t = ⋂ i ∈ F, (fun x : ℤ → S ↦ x i) ⁻¹' (t i) by ext; simp]
    exact Finset.measurableSet_biInter F fun i hi ↦
      measurable_cylinderEvent_apply (hF hi) (Set.toFinite (t i)).measurableSet

private lemma setIntegral_eq_of_finsetPi' {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : Measure (ℤ → S)} {Δ : Set ℤ} {f₁ f₂ : (ℤ → S) → ℝ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ)
    (hbase : ∀ (F : Finset ℤ) (t : ℤ → Set S), (F : Set ℤ) ⊆ Δ →
      ∫ x in (F : Set ℤ).pi t, f₁ x ∂μ = ∫ x in (F : Set ℤ).pi t, f₂ x ∂μ)
    {A : Set (ℤ → S)} (hA : MeasurableSet[cylinderEvents Δ] A) :
    ∫ x in A, f₁ x ∂μ = ∫ x in A, f₂ x ∂μ := by
  have huniv : ∫ x, f₁ x ∂μ = ∫ x, f₂ x ∂μ := by simpa using hbase ∅ (fun _ ↦ Set.univ) (by simp)
  refine MeasurableSpace.induction_on_inter
    (C := fun B _ ↦ ∫ x in B, f₁ x ∂μ = ∫ x in B, f₂ x ∂μ)
    (cylinderEvents_eq_generateFrom_finsetPi' (S := S) Δ)
    (isPiSystem_finsetPiFamily' S Δ) (by simp) ?_ ?_ ?_ A hA
  · rintro _ ⟨F, t, hF, rfl⟩; exact hbase F t hF
  · intro B hB ih
    have h1 := integral_add_compl (cylinderEvents_le_pi B hB) hf₁
    have h2 := integral_add_compl (cylinderEvents_le_pi B hB) hf₂; linarith
  · intro B hdisj hBm ih
    rw [integral_iUnion (fun n ↦ cylinderEvents_le_pi _ (hBm n)) hdisj hf₁.integrableOn,
      integral_iUnion (fun n ↦ cylinderEvents_le_pi _ (hBm n)) hdisj hf₂.integrableOn]
    exact tsum_congr ih

section PropGSteps

variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S]
  [MeasurableSpace S] (V : Specification ℤ S) (gV : (ℤ → S) → ℝ)

private lemma prop_g_stepA [DiscreteTopology S] [BorelSpace S]
    (hpos : V.IsPositive) (hcont : V.IsContinuous) (hg_cont : Continuous gV)
    (hlim : ∀ x : ℤ → S,
      Tendsto (fun n : ℕ ↦ V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x)
        atTop (𝓝 (gV x))) :
    IsGFunction gV ∧ ∀ x : ℤ → S, 0 < gV x := by
  obtain ⟨c, hc_pos, hc_le⟩ := piSet_Icc_lower_bound V hcont hpos
  have hg_pos : ∀ x : ℤ → S, 0 < gV x := fun x ↦
    hc_pos.trans_le (ge_of_tendsto (hlim x) (Filter.Eventually.of_forall fun n ↦ hc_le n x))
  have hg_sum : ∀ x : ℤ → S, (∑ s : S, gV (updateCoord x 0 s)) = 1 := fun x ↦ by
    have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ s : S,
        V.piSet (Finset.Icc (0 : ℤ) (n : ℤ))
          (cylinder ({0} : Finset ℤ) (updateCoord x 0 s)) (updateCoord x 0 s))
        atTop (𝓝 (∑ s : S, gV (updateCoord x 0 s))) :=
      tendsto_finsetSum Finset.univ fun s _ ↦ hlim (updateCoord x 0 s)
    have hconst : ∀ n : ℕ, (∑ s : S, V.piSet (Finset.Icc (0 : ℤ) (n : ℤ))
        (cylinder ({0} : Finset ℤ) (updateCoord x 0 s)) (updateCoord x 0 s)) = 1 := fun n ↦ by
      set Λ : Finset ℤ := Finset.Icc (0 : ℤ) (n : ℤ)
      have hterm : ∀ s : S,
          V.piSet Λ (cylinder ({0} : Finset ℤ) (updateCoord x 0 s)) (updateCoord x 0 s) =
            V.piSet Λ (cylinder ({0} : Finset ℤ) (fun _ ↦ s)) x := fun s ↦ by
        rw [cylinder_singleton_eq, updateCoord_same]
        refine piSet_eq_of_agreeOn_compl V _ (agreeOn_mono (fun i hi ↦ by
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, Set.mem_singleton_iff, Λ]
            at hi ⊢; omega) (agreeOn_updateCoord_compl x 0 s))
      simp_rw [hterm, V.piSet_apply, V.piEval_apply, sumOutside_eq_sum_patch]
      rw [Finset.sum_comm]
      have hinner : ∀ ζ : Λ → S, (∑ s : S, V.phi Λ (patch Λ x ζ) *
          (cylinder ({0} : Finset ℤ) (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) (patch Λ x ζ)) =
            V.phi Λ (patch Λ x ζ) := fun ζ ↦ by
        rw [← Finset.mul_sum, Finset.sum_eq_single (patch Λ x ζ 0)]
        · simp [SymbolicDynamics.FullShift.mem_cylinder]
        · intro s _ hne
          simp [show patch Λ x ζ ∉ cylinder ({0} : Finset ℤ) (fun _ ↦ s) from fun h ↦
            hne (h 0 (Finset.mem_singleton_self 0)).symm]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      simp_rw [hinner, ← sumOutside_eq_sum_patch]
      exact V.sum_eq_one Λ x ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    simp_rw [hconst] at hsum_lim
    exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
  have hg_agree : ∀ x y : ℤ → S, agreeOn (Set.Iic (0 : ℤ)) x y → gV x = gV y := fun x y hxy ↦ by
    let z : ℕ → ℤ → S := fun k i ↦ if i ≤ (k : ℤ) then y i else x i
    have hzk : ∀ k : ℕ, gV (z k) = gV x := fun k ↦
      tendsto_nhds_unique (hlim (z k)) ((hlim x).congr' <| by
        filter_upwards [eventually_ge_atTop k] with n hn
        have hcyl : cylinder ({0} : Finset ℤ) (z k) = cylinder ({0} : Finset ℤ) x := by
          rw [cylinder_singleton_eq 0 (z k), cylinder_singleton_eq 0 x]
          have hz0 : z k 0 = x 0 := by
            simp only [z, Nat.cast_nonneg, ↓reduceIte]
            exact (agreeOn_iff.mp hxy 0 (by simp)).symm
          rw [hz0]
        rw [hcyl]
        refine (piSet_eq_of_agreeOn_compl V _ (agreeOn_iff.mpr fun i hi ↦ ?_)).symm
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc] at hi
        by_cases hi0 : i ≤ 0
        · simp only [z, show i ≤ (k : ℤ) by omega, ↓reduceIte]
          exact (agreeOn_iff.mp hxy i hi0).symm
        · simp [z, show ¬ i ≤ (k : ℤ) by omega])
    have hztend : Tendsto z atTop (𝓝 y) := tendsto_pi_nhds.mpr fun i ↦
      tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop i.toNat] with k hk
        simp [z, show i ≤ (k : ℤ) by omega]
    have hg_tend : Tendsto (fun k ↦ gV (z k)) atTop (𝓝 (gV y)) :=
      (hg_cont.tendsto y).comp hztend
    simp_rw [hzk] at hg_tend
    exact tendsto_nhds_unique tendsto_const_nhds hg_tend
  have hg_meas : Measurable[cylinderEvents (Set.Iic (0 : ℤ))] gV := by
    let trunc : (ℤ → S) → (ℤ → S) := fun x i ↦ if i ≤ 0 then x i else Classical.arbitrary S
    have htrunc : Measurable[cylinderEvents (Set.Iic (0 : ℤ))] trunc :=
      @measurable_pi_iff _ _ _ (cylinderEvents (Set.Iic (0 : ℤ))) _ _ |>.mpr fun i ↦ by
        by_cases hi : i ≤ 0
        · simpa [trunc, hi] using measurable_cylinderEvent_apply (Δ := Set.Iic (0 : ℤ)) hi
        · simp [trunc, hi]
    rw [show gV = gV ∘ trunc from funext fun x ↦
      hg_agree x (trunc x) (agreeOn_iff.mpr fun i hi ↦ by simp [trunc, Set.mem_Iic.mp hi])]
    exact hg_cont.measurable.comp htrunc
  exact ⟨isGFunction_iff.mpr ⟨hg_meas, fun x ↦ (hg_pos x).le, hg_sum⟩, hg_pos⟩

omit [Nonempty S] in
private lemma prop_g_stepB [DiscreteTopology S] [BorelSpace S] (hshift : V.IsShiftInvariant)
    (hg : IsGFunction gV)
    (hlim : ∀ x : ℤ → S,
      Tendsto (fun n : ℕ ↦ V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x)
        atTop (𝓝 (gV x)))
    {μ : Measure (ℤ → S)} (hG : V.IsGibbsState μ) : IsGChain gV μ := by
  obtain ⟨hprob, hdlr⟩ := (V.isGibbsState_iff_isVolDLRCompatible μ).mp hG
  refine isGChain_iff.mpr ⟨hprob, fun n s ↦ ?_⟩
  let C : Set (ℤ → S) := cylinder ({n} : Finset ℤ) (fun _ ↦ s)
  have hC : MeasurableSet C := measurableSet_cylinder {n} (fun _ ↦ s)
  have hind_int : Integrable (C.indicator (1 : (ℤ → S) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hC
  let f : (ℤ → S) → ℝ := fun x ↦ gV (shift n (updateCoord x n s))
  have hf_meas := hg.measurable_shift_updateCoord n s
  have hf_int : Integrable f μ :=
    Integrable.of_bound (hf_meas.mono cylinderEvents_le_pi le_rfl).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_one _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi hind_int
    (fun _ _ _ ↦ hf_int.integrableOn) ?_ hf_meas.stronglyMeasurable.aestronglyMeasurable).symm
  intro B hB _
  have hB_pi : MeasurableSet B := cylinderEvents_le_pi B hB
  let F : ℕ → (ℤ → S) → ℝ := fun k x ↦ V.piSet (Finset.Icc n (n + (k : ℤ))) C x
  have hF_meas : ∀ k : ℕ, Measurable (F k) := fun k ↦ by
    rw [show F k = fun x ↦ sumOutside (Finset.Icc n (n + (k : ℤ))) x
        (fun y ↦ V.phi (Finset.Icc n (n + (k : ℤ))) y * C.indicator 1 y) from
      funext fun x ↦ by dsimp only [F]; rw [V.piSet_apply, V.piEval_apply]]
    exact measurable_sumOutside _ ((V.measurable _).mul (measurable_const.indicator hC))
  have hF_eq : ∀ k : ℕ,
      ∫ x in B, F k x ∂μ = ∫ x in B, C.indicator (1 : (ℤ → S) → ℝ) x ∂μ := fun k ↦ by
    let Λ : Finset ℤ := Finset.Icc n (n + (k : ℤ))
    have hΛ : Λ.Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hB_compl : MeasurableSet[cylinderEvents (Λᶜ : Set ℤ)] B :=
      cylinderEvents_mono (fun i hi ↦ by
        simp only [Set.mem_Iic] at hi
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, Λ]; omega) B hB
    let hCB : (ℤ → S) → ℝ := (C ∩ B).indicator 1
    have hdlr_eq := hdlr Λ hCB (measurable_const.indicator (hC.inter hB_pi))
      ⟨1, fun x ↦ by by_cases hx : x ∈ C ∩ B <;> simp [hCB, hx]⟩
    have hLHS : ∫ x in B, F k x ∂μ =
        ∫ x, (∫ y, hCB (spliceConfig Λ y x) ∂(V.volKernel Λ x)) ∂μ := by
      rw [← integral_indicator hB_pi]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        (integral_volKernel_indicator_inter_aux V hΛ hC hB_compl x).symm)
    have hRHS : ∫ x, hCB x ∂μ = ∫ x in B, C.indicator (1 : (ℤ → S) → ℝ) x ∂μ := by
      rw [← integral_indicator hB_pi]; congr 1; ext x
      by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C <;> simp [hCB, hxB, hxC]
    rw [hLHS, ← hdlr_eq, hRHS]
  have hF_lim : ∀ x : ℤ → S, Tendsto (fun k ↦ F k x) atTop (𝓝 (f x)) := fun x ↦ by
    have hEq : ∀ k : ℕ, F k x =
        V.piSet (Finset.Icc (0 : ℤ) (k : ℤ))
          (cylinder ({0} : Finset ℤ) (shift n (updateCoord x n s)))
          (shift n (updateCoord x n s)) := fun k ↦ by
      dsimp only [F, C]
      have hC' : cylinder ({n} : Finset ℤ) (fun _ ↦ s) =
          cylinder ({n} : Finset ℤ) (updateCoord x n s) := by
        rw [cylinder_singleton_eq n (updateCoord x n s), updateCoord_same]
      rw [hC', piSet_eq_of_agreeOn_compl V _ (agreeOn_mono (fun i hi ↦ by
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, Set.mem_singleton_iff]
          at hi ⊢; omega) (agreeOn_symm (agreeOn_updateCoord_compl x n s)))]
      exact piSet_Icc_shift V hshift n k (updateCoord x n s) (updateCoord x n s)
    simp_rw [hEq]; exact hlim (shift n (updateCoord x n s))
  have hdom : Tendsto (fun k ↦ ∫ x in B, F k x ∂μ) atTop (𝓝 (∫ x in B, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hF_meas k).aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun k ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (piSet_nonneg V _ _ _)]
        exact piSet_le_one V ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ C x)
      (Filter.Eventually.of_forall hF_lim)
  simp_rw [hF_eq] at hdom
  exact tendsto_nhds_unique hdom tendsto_const_nhds

private lemma prop_g_ratio_tendsto (hpos : V.IsPositive) (hcont : V.IsContinuous)
    (hshift : V.IsShiftInvariant) (hg_pos : ∀ x, 0 < gV x)
    (hlim : ∀ x : ℤ → S,
      Tendsto (fun n : ℕ ↦ V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x)
        atTop (𝓝 (gV x)))
    (n : ℤ) (x : ℤ → S) (s t : S) :
    Tendsto (fun m : ℕ ↦
        (∏ i ∈ Finset.Icc n (n + (m : ℤ)), gV (shift i (updateCoord x n s))) /
          ∏ i ∈ Finset.Icc n (n + (m : ℤ)), gV (shift i (updateCoord x n t)))
      atTop (𝓝 (V.phi {n} (updateCoord x n s) / V.phi {n} (updateCoord x n t))) := by
  have hpos' := (V.isPositive_iff).mp hpos
  have hcont' := (V.isContinuous_iff).mp hcont
  let P : ℕ → S → ℝ := fun m u ↦
    ∏ i ∈ Finset.Icc n (n + (m : ℤ)), gV (shift i (updateCoord x n u))
  have hP_pos : ∀ m u, 0 < P m u := fun m u ↦ Finset.prod_pos fun _ _ ↦ hg_pos _
  have hP_lim : ∀ (m : ℕ) (u : S),
      Tendsto (fun r : ℕ ↦
        V.piSet (Finset.Icc n (n + (m : ℤ) + 1 + (r : ℤ)))
          (cylinder (Finset.Icc n (n + (m : ℤ))) (updateCoord x n u)) (updateCoord x n u))
        atTop (𝓝 (P m u)) := fun m u ↦ by
    simp_rw [fun r : ℕ ↦ (prod_piSet_Icc_eq V m n (n + (m : ℤ) + 1 + (r : ℤ)) (by omega)
      (updateCoord x n u)).symm]
    refine tendsto_finsetProd (Finset.Icc n (n + (m : ℤ))) fun i hi ↦ ?_
    have him : i ≤ n + (m : ℤ) := (Finset.mem_Icc.mp hi).2
    let d : ℕ := (n + (m : ℤ) + 1 - i).toNat
    have hEq : ∀ r : ℕ,
        V.piSet (Finset.Icc i (n + (m : ℤ) + 1 + (r : ℤ)))
          (cylinder ({i} : Finset ℤ) (updateCoord x n u)) (updateCoord x n u) =
          V.piSet (Finset.Icc (0 : ℤ) ((r + d : ℕ) : ℤ))
            (cylinder ({0} : Finset ℤ) (shift i (updateCoord x n u)))
            (shift i (updateCoord x n u)) := fun r ↦ by
      rw [← show i + ((r + d : ℕ) : ℤ) = n + (m : ℤ) + 1 + (r : ℤ) by omega]
      exact piSet_Icc_shift V hshift i (r + d) (updateCoord x n u) (updateCoord x n u)
    simp_rw [hEq]
    exact (hlim (shift i (updateCoord x n u))).comp (tendsto_add_atTop_nat d)
  let q : (ℤ → S) → ℝ := fun y ↦ V.phi {n} (updateCoord y n s) / V.phi {n} (updateCoord y n t)
  have hupd_cont : ∀ u : S, Continuous (fun y : ℤ → S ↦ updateCoord y n u) := fun u ↦
    continuous_pi fun i ↦ by
      by_cases hi : i = n
      · subst hi; simpa [updateCoord_same] using continuous_const
      · simpa [updateCoord_of_ne hi] using continuous_apply i
  have hq_cont : Continuous q :=
    ((hcont' {n} (Finset.singleton_nonempty n)).comp (hupd_cont s)).div
      ((hcont' {n} (Finset.singleton_nonempty n)).comp (hupd_cont t))
      fun y ↦ (hpos' {n} _ (Finset.singleton_nonempty n)).ne'
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hU : IsOpen {y : ℤ → S | |q y - q x| < ε / 2} :=
    isOpen_lt (hq_cont.sub continuous_const).norm continuous_const
  obtain ⟨F, u, hu, hFsub⟩ := isOpen_pi_iff.mp hU x (by simp [half_pos hε])
  refine ⟨(F.image Int.natAbs).sup id + n.natAbs, fun m hm ↦ ?_⟩
  let M : ℤ := n + (m : ℤ)
  have hM_ge : ∀ i ∈ F, i ≤ M := fun i hi ↦ by
    have hiF : i.natAbs ≤ (F.image Int.natAbs).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem Int.natAbs hi)
    omega
  have hratio_bnd : ∀ r : ℕ,
      let Λ := Finset.Icc n (M + 1 + (r : ℤ))
      let A := V.piSet Λ (cylinder (Finset.Icc n M) (updateCoord x n s)) (updateCoord x n s)
      let B := V.piSet Λ (cylinder (Finset.Icc n M) (updateCoord x n t)) (updateCoord x n t)
      q x - ε / 2 ≤ A / B ∧ A / B ≤ q x + ε / 2 := fun r ↦ by
    dsimp only
    let Λ : Finset ℤ := Finset.Icc n (M + 1 + (r : ℤ))
    let J : Finset ℤ := Finset.Icc (M + 1) (M + 1 + (r : ℤ))
    have hΛ_ne : Λ.Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hsub : Finset.Icc n M ⊆ Λ := fun _ hi ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by have := (Finset.mem_Icc.mp hi).2; omega⟩
    have hsdiff : Λ \ Finset.Icc n M = J := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_Icc, Λ, J]; omega
    have hterm_eq : ∀ v : S,
        V.piSet Λ (cylinder (Finset.Icc n M) (updateCoord x n v)) (updateCoord x n v) =
          ∑ ζ : J → S, V.phi {n} (updateCoord (patch J x ζ) n v) *
            sumOutside {n} (patch J x ζ) (V.phi Λ) := fun v ↦ by
      rw [piSet_cylinder_eq_sumOutside_sdiff V hsub, hsdiff, sumOutside_eq_sum_patch]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      have hp : patch J (updateCoord x n v) ζ = updateCoord (patch J x ζ) n v := by
        ext i; by_cases hiJ : i ∈ J
        · have hin : i ≠ n := by have := (Finset.mem_Icc.mp hiJ).1; omega
          rw [patch_of_mem hiJ, updateCoord_of_ne hin, patch_of_mem hiJ]
        · rcases eq_or_ne i n with rfl | hin
          · rw [patch_of_notMem hiJ, updateCoord_same, updateCoord_same]
          · rw [patch_of_notMem hiJ, updateCoord_of_ne hin, updateCoord_of_ne hin,
              patch_of_notMem hiJ]
      rw [hp, V.consistent (Finset.singleton_nonempty n)
        (Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))]
      congr 1
      exact sumOutside_eq_of_agreeOn_compl
        (by rw [Finset.coe_singleton]; exact agreeOn_updateCoord_compl _ n v) _
    have hB_pos : 0 < V.piSet Λ (cylinder (Finset.Icc n M) (updateCoord x n t))
        (updateCoord x n t) := by
      rw [piSet_cylinder_eq_sumOutside_sdiff V hsub, hsdiff]
      exact sumOutside_pos J _ fun y ↦ hpos' Λ y hΛ_ne
    have hq_patch : ∀ ζ : J → S, |q (patch J x ζ) - q x| < ε / 2 := fun ζ ↦ hFsub fun i hi ↦ by
      have hiJ : i ∉ J := fun h ↦ by
        have := (Finset.mem_Icc.mp h).1; have := hM_ge i hi; omega
      rw [patch_of_notMem hiJ]; exact (hu i hi).2
    rw [le_div_iff₀ hB_pos, div_le_iff₀ hB_pos, hterm_eq s, hterm_eq t,
      Finset.mul_sum, Finset.mul_sum]
    constructor <;> refine Finset.sum_le_sum fun ζ _ ↦ ?_
    · have hqt := hpos' {n} (updateCoord (patch J x ζ) n t) (Finset.singleton_nonempty n)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hqt).mp (by linarith [(abs_sub_lt_iff.mp (hq_patch ζ)).2]))
        (sumOutside_nonneg {n} _ (V.nonneg Λ))
    · have hqt := hpos' {n} (updateCoord (patch J x ζ) n t) (Finset.singleton_nonempty n)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hqt).mp (by linarith [(abs_sub_lt_iff.mp (hq_patch ζ)).1]))
        (sumOutside_nonneg {n} _ (V.nonneg Λ))
  have hdiv_lim := (hP_lim m s).div (hP_lim m t) (hP_pos m t).ne'
  have hlo := ge_of_tendsto hdiv_lim (Filter.Eventually.of_forall fun r ↦ (hratio_bnd r).1)
  have hhi := le_of_tendsto hdiv_lim (Filter.Eventually.of_forall fun r ↦ (hratio_bnd r).2)
  change dist (P m s / P m t) (q x) < ε
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma prop_g_R_tendsto (hpos : V.IsPositive) (hcont : V.IsContinuous)
    (hshift : V.IsShiftInvariant) (hg_pos : ∀ x, 0 < gV x)
    (hlim : ∀ x : ℤ → S,
      Tendsto (fun n : ℕ ↦ V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x)
        atTop (𝓝 (gV x)))
    (n : ℤ) (x : ℤ → S) (s : S) :
    Tendsto (fun m : ℕ ↦
        (∏ i ∈ Finset.Icc n (n + (m : ℤ)), gV (shift i (updateCoord x n s))) /
          ∑ t : S, ∏ i ∈ Finset.Icc n (n + (m : ℤ)), gV (shift i (updateCoord x n t)))
      atTop (𝓝 (V.phi {n} (updateCoord x n s))) := by
  have hsum_lim := tendsto_finsetSum Finset.univ fun t _ ↦
    prop_g_ratio_tendsto V gV hpos hcont hshift hg_pos hlim n x t s
  have hsum_val : (∑ t : S, V.phi {n} (updateCoord x n t) / V.phi {n} (updateCoord x n s)) =
      (V.phi {n} (updateCoord x n s))⁻¹ := by
    rw [← Finset.sum_div, ← sumOutside_singleton, V.sum_eq_one {n} x (Finset.singleton_nonempty n),
      one_div]
  rw [hsum_val] at hsum_lim
  have hinv := hsum_lim.inv₀
    (inv_ne_zero ((V.isPositive_iff).mp hpos {n} _ (Finset.singleton_nonempty n)).ne')
  rw [inv_inv] at hinv
  exact hinv.congr fun m ↦ by rw [← Finset.sum_div, inv_div]

private lemma prop_g_stepC [DiscreteTopology S] [BorelSpace S] (hpos : V.IsPositive)
    (hcont : V.IsContinuous) (hshift : V.IsShiftInvariant) (hg : IsGFunction gV)
    (hg_pos : ∀ x, 0 < gV x)
    (hlim : ∀ x : ℤ → S,
      Tendsto (fun n : ℕ ↦ V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x)
        atTop (𝓝 (gV x)))
    {μ : Measure (ℤ → S)} (hchain : IsGChain gV μ) : V.IsGibbsState μ := by
  have hprob : IsProbabilityMeasure μ := hchain.isProbabilityMeasure
  refine (V.isGibbsState_iff_singletons hpos μ).mpr ⟨hprob, fun n s ↦ ?_⟩
  let C : Set (ℤ → S) := cylinder ({n} : Finset ℤ) (fun _ ↦ s)
  have hind_int : Integrable (C.indicator (1 : (ℤ → S) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_cylinder {n} (fun _ ↦ s))
  let f : (ℤ → S) → ℝ := fun x ↦ V.phi {n} (updateCoord x n s)
  have hf_meas : Measurable[cylinderEvents ({n}ᶜ : Set ℤ)] f :=
    (V.measurable {n}).comp <|
      @measurable_pi_iff _ _ _ (cylinderEvents ({n}ᶜ : Set ℤ)) _ _ |>.mpr fun i ↦ by
        rcases eq_or_ne i n with rfl | hi
        · simp [updateCoord_same]
        · simpa [updateCoord_of_ne hi] using
            measurable_cylinderEvent_apply (Δ := ({n}ᶜ : Set ℤ)) hi
  have hf_int : Integrable f μ :=
    Integrable.of_bound (hf_meas.mono cylinderEvents_le_pi le_rfl).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (V.nonneg {n} _)]
        exact V.phi_le_one (Finset.singleton_nonempty n) _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi hind_int
    (fun _ _ _ ↦ hf_int.integrableOn) ?_ hf_meas.stronglyMeasurable.aestronglyMeasurable).symm
  intro B hB _
  refine setIntegral_eq_of_finsetPi' hf_int hind_int (fun F t hF ↦ ?_) hB
  let E : Set (ℤ → S) := (F : Set ℤ).pi t
  let R : ℕ → (ℤ → S) → ℝ := fun m x ↦
    (∏ i ∈ Finset.Icc n (n + (m : ℤ)), gV (shift i (updateCoord x n s))) /
      ∑ u : S, ∏ i ∈ Finset.Icc n (n + (m : ℤ)), gV (shift i (updateCoord x n u))
  have hR_meas : ∀ m : ℕ, Measurable (R m) := fun m ↦ by
    have hterm : ∀ u : S, Measurable
        (fun x : ℤ → S ↦ ∏ i ∈ Finset.Icc n (n + (m : ℤ)), gV (shift i (updateCoord x n u))) :=
      fun u ↦ Finset.measurable_prod _ fun i _ ↦
        hg.measurable.comp ((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i + j)).comp
          (measurable_updateCoord (Ξ := fun _ : ℤ ↦ S) n u))
    exact (hterm s).div (Finset.measurable_sum Finset.univ fun u _ ↦ hterm u)
  have hdom : Tendsto (fun m : ℕ ↦ ∫ x in E, R m x ∂μ) atTop (𝓝 (∫ x in E, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (hR_meas m).aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
        have hp : 0 < ∏ i ∈ Finset.Icc n (n + (m : ℤ)), gV (shift i (updateCoord x n s)) :=
          Finset.prod_pos fun _ _ ↦ hg_pos _
        have hle := Finset.single_le_sum
          (f := fun u : S ↦ ∏ i ∈ Finset.Icc n (n + (m : ℤ)), gV (shift i (updateCoord x n u)))
          (fun u _ ↦ Finset.prod_nonneg fun _ _ ↦ (hg_pos _).le) (Finset.mem_univ s)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp.le (hp.trans_le hle).le)]
        exact (div_le_one (hp.trans_le hle)).mpr hle)
      (Filter.Eventually.of_forall fun x ↦
        prop_g_R_tendsto V gV hpos hcont hshift hg_pos hlim n x s)
  have hconst : ∀ᶠ m : ℕ in atTop,
      ∫ x in E, R m x ∂μ = ∫ x in E, C.indicator (1 : (ℤ → S) → ℝ) x ∂μ := by
    filter_upwards [eventually_ge_atTop ((F.image Int.natAbs).sup id + n.natAbs)] with m hm
    have hF_sub : (F : Set ℤ) ⊆ Set.Iic (n + (m : ℤ)) \ {n} := fun i hi ↦ by
      have hiF : i.natAbs ≤ (F.image Int.natAbs).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem Int.natAbs hi)
      exact ⟨by change i ≤ n + (m : ℤ); omega, hF hi⟩
    have hE_meas : MeasurableSet[cylinderEvents (Set.Iic (n + (m : ℤ)) \ {n})] E := by
      rw [cylinderEvents_eq_generateFrom_finsetPi']
      exact MeasurableSpace.measurableSet_generateFrom ⟨F, t, hF_sub, rfl⟩
    rw [← setIntegral_condExp cylinderEvents_le_pi hind_int hE_meas]
    exact setIntegral_congr_ae (cylinderEvents_le_pi E hE_meas)
      ((hchain.condExp_singleton_Iic_diff hg hg_pos (by omega : n ≤ n + (m : ℤ)) s).mono
        fun x hx _ ↦ hx.symm)
  exact tendsto_nhds_unique hdom (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))

end PropGSteps

end PropGHelpers

/-! ### Equivalence of Gibbs states and `g`-chains, Keane existence, and lacunary Bernoullicity -/

section MainTheorems

/-- Let `V` be a positive, continuous, shift-invariant specification on `ℤ → S`. If
`π_{[0,n]}^V([x]_{0} | x)` converges pointwise to a continuous function `gV : (ℤ → S) → ℝ`, then
`gV` is a positive continuous `g`-function and a measure `μ` is a Gibbs state for `V` if and only
if `μ` is a `gV`-chain. -/
theorem prop_g {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S]
    (V : Specification ℤ S) (hpos : V.IsPositive) (hcont : V.IsContinuous)
    (hshift : V.IsShiftInvariant) (gV : (ℤ → S) → ℝ) (hg_cont : Continuous gV)
    (hlim : ∀ x : ℤ → S,
      Tendsto (fun n : ℕ ↦ V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x)
        atTop (𝓝 (gV x))) :
    IsGFunction gV ∧ (∀ x, 0 < gV x) ∧ Continuous gV ∧
      ∀ μ : Measure (ℤ → S), V.IsGibbsState μ ↔ IsGChain gV μ := by
  obtain ⟨hg, hg_pos⟩ := prop_g_stepA V gV hpos hcont hg_cont hlim
  exact ⟨hg, hg_pos, hg_cont, fun μ ↦
    ⟨prop_g_stepB V gV hshift hg hlim, prop_g_stepC V gV hpos hcont hshift hg hg_pos hlim⟩⟩

/-- Keane's existence theorem: every continuous `g`-function on a finite discrete nonempty
alphabet admits at least one shift-invariant `g`-measure. -/
theorem exists_isGMeasure_paper {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] {g : (ℤ → S) → ℝ}
    (hg : IsGFunction g) (hcont : Continuous g) :
    ∃ μ : Measure (ℤ → S), IsGMeasure g μ :=
  exists_isGMeasure_of_continuous hg hcont

/-- Conditional lacunary uniqueness and Bernoullicity criterion for `g`-chains: under
`HulseGChainBernoulliHypothesis`, if `g` is a positive continuous `g`-function on `ℤ → S` whose
lacunary geometric block sums of `(log (ratioSup [-i, 0] g)) ^ 2` vanish for some `λ > 1`, then
`g` admits a unique `g`-chain `μ`, which is shift-invariant and Bernoulli. -/
theorem thm_c {S : Type u} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] (hHulse : HulseGChainBernoulliHypothesis.{u})
    {g : (ℤ → S) → ℝ} (hg : IsGFunction g) (hpos : ∀ x, 0 < g x) (hcont : Continuous g)
    (hlac : ∃ lam : ℝ, 1 < lam ∧ Tendsto
      (fun n : ℕ ↦ ∑ i ∈ Finset.Icc ⌈lam ^ ((n : ℤ) - 1)⌉₊ ⌈lam ^ (n : ℤ)⌉₊,
        (Real.log (ratioSup (Set.Icc (-(i : ℤ)) 0) g)) ^ 2)
      atTop (𝓝 0)) :
    ∃ (μ : Measure (ℤ → S)) (_ : IsProbabilityMeasure μ),
      IsGChain g μ ∧ (∀ ν : Measure (ℤ → S), IsGChain g ν → ν = μ) ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧
      MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ := by
  simp_rw [ratioSup_eq_configRatioSup] at hlac
  exact hulseGChainBernoulliHypothesis_iff.mp hHulse S g hg hpos hcont hlac

/-- Base invariance of the lacunary square-logarithmic condition: vanishing of the geometric block
sums `∑ i ∈ [⌈λ ^ (n - 1)⌉₊, ⌈λ ^ n⌉₊], (log (ratioSup [-i, 0] g)) ^ 2` as `n → ∞` is independent
of the choice of base `λ > 1`. -/
theorem thm_c_lacunary_iff {S : Type*} (g : (ℤ → S) → ℝ) {lam₁ lam₂ : ℝ}
    (hlam₁ : 1 < lam₁) (hlam₂ : 1 < lam₂) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc ⌈lam₁ ^ ((n : ℤ) - 1)⌉₊ ⌈lam₁ ^ (n : ℤ)⌉₊,
        (Real.log (ratioSup (Set.Icc (-(i : ℤ)) 0) g)) ^ 2) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc ⌈lam₂ ^ ((n : ℤ) - 1)⌉₊ ⌈lam₂ ^ (n : ℤ)⌉₊,
        (Real.log (ratioSup (Set.Icc (-(i : ℤ)) 0) g)) ^ 2) atTop (𝓝 0) :=
  tendsto_sum_Icc_ceil_zpow_iff (fun _ ↦ sq_nonneg _) hlam₁ hlam₂

end MainTheorems

end Papers.arxiv_2504_15750
