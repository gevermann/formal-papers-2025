module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Takayuki Watanabe, "On the
   topology of the limit sets of non-autonomous iterated function systems", arXiv:2510.23255,
   https://arxiv.org/abs/2510.23255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.SelfSimilarDimension
public import Papers.arxiv_2510_23255.SierpinskiGasket

import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Hausdorff Dimension of the Sierpiński Gasket and Codimension-1 Non-Autonomous Sub-IFS

Formalization of the Hausdorff dimension claims in Example 2.5 (`arXivVer2.tex`, lines 610–615) and
Remark 1.4 (`L392–394`) of `arXiv:2510.23255v2`, proved under standard Lean axioms:
1. `dimH_sierpinskiGasket`: the autonomous Sierpiński gasket $X$ on any equilateral triangle of
   positive side length $L > 0$ has Hausdorff dimension $\dim_{\mathrm{H}}(X) = \log 3 / \log 2$.
2. `dimH_sierpinskiSubLimitSet_of_forall_mem_codimOneFinset`: for every $n \ge 1$ and every
   sequence $\omega$ of $(3^n - 1)$-element subsets of $I = \{0, 1, 2\}^n$, the non-autonomous
   limit set $J(\omega) \subseteq X$ has exact Hausdorff dimension
   $\dim_{\mathrm{H}}(J(\omega)) = \log(3^n - 1) / \log(2^n)$.
3. `ae_isTotallyDisconnected_and_dimH_sierpinskiSubLimitSet`: under i.i.d. uniform selection from
   $\mathcal{P}_1(I)$, $J(\omega)$ is almost surely simultaneously totally disconnected and of
   Hausdorff dimension $\log(3^n - 1) / \log(2^n)$, which converges to $\log 3 / \log 2$ as
   $n \to \infty$ (`tendsto_sierpinskiCodimOneDim_atTop`,
   `exists_totallyDisconnected_sierpinskiSubLimitSet_dimH_close`).

## Main declarations

- `Papers.arxiv_2510_23255.satisfiesOSC_gasketMap`,
  `Papers.arxiv_2510_23255.dimH_sierpinskiGasket`: Open Set Condition and Moran dimension
  $\log 3 / \log 2$ for the Sierpiński gasket.
- `Papers.arxiv_2510_23255.sierpinskiCodimOneDim`: closed-form dimension
  $\log(3^n - 1) / \log(2^n)$.
- `Papers.arxiv_2510_23255.dimH_sierpinskiSubLimitSet_of_forall_mem_codimOneFinset`: exact
  deterministic Hausdorff dimension of every codimension-1 non-autonomous gasket sub-IFS.
- `Papers.arxiv_2510_23255.ae_isTotallyDisconnected_and_dimH_sierpinskiSubLimitSet`: almost-sure
  total disconnectedness and Hausdorff dimension $\log(3^n - 1) / \log(2^n)$.
- `Papers.arxiv_2510_23255.tendsto_sierpinskiCodimOneDim_atTop`,
  `Papers.arxiv_2510_23255.exists_totallyDisconnected_sierpinskiSubLimitSet_dimH_close`:
  convergence to $\log 3 / \log 2$ and existence of totally disconnected sub-limit sets with
  Hausdorff dimension arbitrarily close to $\dim_{\mathrm{H}}(X) = \log 3 / \log 2$.

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  - Remark 1.4 (`L392–394`) and Section 2, Example 2.5 (`L603–615`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_23255

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Hausdorff dimension $\log 3 / \log 2$ of the autonomous Sierpiński gasket -/

/-- The Sierpiński gasket IFS `{gasketMap p i}_{i : Fin 3}` satisfies the Open Set Condition on
`gasketOpenTriangle p`. -/
theorem satisfiesOSC_gasketMap {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) :
    Dynamics.SatisfiesOSC (gasketMap p) :=
  ⟨gasketOpenTriangle p, isOpen_gasketOpenTriangle p, isBounded_gasketOpenTriangle p,
    gasketOpenTriangle_nonempty hL hp,
    fun i ↦ (mapsTo_gasketMap_gasketOpenTriangle hL hp i).image_subset,
    fun _ _ hij ↦ disjoint_gasketMap_image_gasketOpenTriangle hL hp hij⟩

/-- Similarity dimension of `{gasketMap p i}_{i : Fin 3}` equals `Real.log 3 / Real.log 2`. -/
theorem similarityDim_gasket :
    Dynamics.similarityDim (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) = Real.log 3 / Real.log 2 := by
  rw [Dynamics.similarityDim_const (by norm_num) (by norm_num)]
  simp only [Fintype.card_fin, Nat.cast_ofNat, one_div, Real.log_inv, neg_neg]

/-- **Hausdorff dimension of the Sierpiński gasket (`arXivVer2.tex`, L613–614)**: for any
equilateral triangle `p` of side length `L > 0` in `EuclideanSpace ℝ (Fin 2)`,
$\dim_{\mathrm{H}}(\text{sierpinskiGasket } p) = \log 3 / \log 2$. -/
theorem dimH_sierpinskiGasket {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) :
    dimH (sierpinskiGasket p : Set (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal (Real.log 3 / Real.log 2) := by
  have hsim : ∀ i : Fin 3, Dynamics.IsContractingSimilarity (1 / 2) (gasketMap p i) :=
    isContractingSimilarity_gasketMap p
  have hattr : ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin 2))) = (sierpinskiGasket p : Set _) := by
    congr 1
    rw [(Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor_eq,
      sierpinskiGasket_def, (isHyperbolicIFSWith_gasketMap p).attractor_eq]
  rw [← hattr,
    Dynamics.dimH_attractor_eq_similarityDim_of_satisfiesOSC hsim (satisfiesOSC_gasketMap hL hp),
    similarityDim_gasket]

/-! ### 2. Exponent arithmetic and ambient stage geometry for codimension-1 sub-IFS -/

/-- Closed-form Hausdorff dimension $\log(3^n - 1) / \log(2^n)$ of the $n$-step codimension-1
gasket sub-IFS (`arXivVer2.tex`, L612–614). -/
def sierpinskiCodimOneDim (n : ℕ) : ℝ :=
  Real.log ((3 : ℝ) ^ n - 1) / Real.log ((2 : ℝ) ^ n)

theorem sierpinskiCodimOneDim_def (n : ℕ) :
    sierpinskiCodimOneDim n = Real.log ((3 : ℝ) ^ n - 1) / Real.log ((2 : ℝ) ^ n) := by
  rfl

private lemma sierpinskiCodimOneDim_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < sierpinskiCodimOneDim n := by
  have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hn
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))

theorem sierpinskiCodimOneDim_lt_log3_div_log2 {n : ℕ} (hn : 1 ≤ n) :
    sierpinskiCodimOneDim n < Real.log 3 / Real.log 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3_pos : 0 < (3 : ℝ) ^ n - 1 := by
    have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hn
    linarith
  have hlog_lt : Real.log ((3 : ℝ) ^ n - 1) < (n : ℝ) * Real.log 3 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log h3_pos (by linarith)
  dsimp only [sierpinskiCodimOneDim]
  rw [Real.log_pow]
  calc Real.log ((3 : ℝ) ^ n - 1) / ((n : ℝ) * Real.log 2)
      < ((n : ℝ) * Real.log 3) / ((n : ℝ) * Real.log 2) :=
        div_lt_div_of_pos_right hlog_lt (mul_pos hn_pos hlog2_pos)
    _ = Real.log 3 / Real.log 2 := mul_div_mul_left _ _ hn_pos.ne'

private lemma rpow_sierpinskiCodimOneDim_eq_inv {n : ℕ} (hn : 1 ≤ n) :
    ((1 / 2 : ℝ) ^ n) ^ sierpinskiCodimOneDim n = (((3 ^ n - 1 : ℕ) : ℝ))⁻¹ := by
  have h3_ge : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
  have hcast : ((3 ^ n - 1 : ℕ) : ℝ) = (3 : ℝ) ^ n - 1 := by
    rw [Nat.cast_sub h3_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hN_pos : 0 < (3 : ℝ) ^ n - 1 := by
    have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hn
    linarith
  have h2_gt : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have hlog2n_pos : 0 < Real.log ((2 : ℝ) ^ n) := Real.log_pos h2_gt
  have hρ_eq : ((1 / 2 : ℝ) ^ n) = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
  have hρ_pos : 0 < (1 / 2 : ℝ) ^ n := by positivity
  rw [hcast, Real.rpow_def_of_pos hρ_pos, hρ_eq, Real.log_inv, sierpinskiCodimOneDim]
  have hexp : -Real.log ((2 : ℝ) ^ n) * (Real.log ((3 : ℝ) ^ n - 1) / Real.log ((2 : ℝ) ^ n)) =
      -Real.log ((3 : ℝ) ^ n - 1) := by
    field_simp [hlog2n_pos.ne']
  rw [hexp, Real.exp_neg, Real.exp_log hN_pos]

private lemma rpow_neg_sierpinskiCodimOneDim_eq_card {n : ℕ} (hn : 1 ≤ n) :
    ((1 / 2 : ℝ) ^ n) ^ (-sierpinskiCodimOneDim n) = ((3 ^ n - 1 : ℕ) : ℝ) := by
  have hρ_pos : 0 < (1 / 2 : ℝ) ^ n := by positivity
  rw [Real.rpow_neg hρ_pos.le, rpow_sierpinskiCodimOneDim_eq_inv hn, inv_inv]

private lemma exists_pow_scale_sandwich {ρ u : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∃ m : ℕ, ρ * u ≤ ρ ^ m ∧ ρ ^ m < u := by
  have htend : Tendsto (fun k : ℕ ↦ ρ ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp (tendsto_add_atTop_nat 1)
  have hex : ∃ k : ℕ, ρ ^ (k + 1) < u := (htend.eventually (gt_mem_nhds hu.1)).exists
  classical
  let k := Nat.find hex
  refine ⟨k + 1, ?_, Nat.find_spec hex⟩
  have hhi : u ≤ ρ ^ k := by
    rcases eq_or_ne k 0 with hk0 | hkne
    · rw [hk0, pow_zero]; exact hu.2
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hkne
      have hmin := not_lt.mp (Nat.find_min hex (hk' ▸ Nat.lt_succ_self k'))
      rwa [hk']
  calc ρ * u ≤ ρ * ρ ^ k := mul_le_mul_of_nonneg_left hhi hρ0.le
    _ = ρ ^ (k + 1) := by rw [pow_succ']

private def stageWordSnocEquiv (I : ℕ → Type*) (k : ℕ) :
    StageWord I 0 k × I k ≃ StageWord I 0 (k + 1) where
  toFun p := stageWordSnoc (Nat.zero_le k) p.1 p.2
  invFun w := (phiVertex (Nat.zero_le k) w, lastCoord (Nat.zero_le k) w)
  left_inv p := Prod.ext (phiVertex_stageWordSnoc (Nat.zero_le k) p.1 p.2)
    (lastCoord_stageWordSnoc (Nat.zero_le k) p.1 p.2)
  right_inv := stageWordSnoc_phiVertex_lastCoord (Nat.zero_le k)

private def ambSubStageMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (ω : ℕ → NonemptySubsets (Fin n → Fin 3)) :
    ∀ {k : ℕ}, StageWord (fun j ↦ ↥(ω j).1) 0 k →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => id
  | k + 1, w =>
    ambSubStageMap p n ω (phiVertex (Nat.zero_le k) w) ∘
      gasketIterMap p n (lastCoord (Nat.zero_le k) w).1

private lemma coe_subIFS_stageMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {n : ℕ} (hn : 1 ≤ n)
    (ω : ℕ → NonemptySubsets (Fin n → Fin 3)) :
    ∀ {k : ℕ} (w : StageWord (fun j ↦ ↥(ω j).1) 0 k) (z : ↥(gasketTriangle p)),
      (((NonautonomousIFS.subIFS (isHyperbolicIFSWith_gasketTriangleIterMap p hn) ω).stageMap w z :
        ↥(gasketTriangle p)) : EuclideanSpace ℝ (Fin 2)) =
        ambSubStageMap p n ω w z.1
  | 0, w, z => by
    rw [(NonautonomousIFS.subIFS _ ω).stageMap_zero 0 w]
    rfl
  | k + 1, w, z => by
    let hr := isHyperbolicIFSWith_gasketTriangleIterMap p hn
    have hstep := congrFun ((NonautonomousIFS.subIFS hr ω).stageMap_succ_right (Nat.zero_le k) w) z
    dsimp only [Function.comp_apply] at hstep
    rw [hstep, coe_subIFS_stageMap p hn ω (phiVertex (Nat.zero_le k) w),
      NonautonomousIFS.subIFS_map, coe_gasketTriangleIterMap]
    rfl

private lemma dist_ambSubStageMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (ω : ℕ → NonemptySubsets (Fin n → Fin 3)) :
    ∀ {k : ℕ} (w : StageWord (fun j ↦ ↥(ω j).1) 0 k) (x y : EuclideanSpace ℝ (Fin 2)),
      dist (ambSubStageMap p n ω w x) (ambSubStageMap p n ω w y) =
        ((1 / 2 : ℝ) ^ n) ^ k * dist x y
  | 0, _, x, y => by simp [ambSubStageMap]
  | k + 1, w, x, y => by
    dsimp only [ambSubStageMap, Function.comp_apply]
    rw [dist_ambSubStageMap p n ω (phiVertex (Nat.zero_le k) w),
      dist_gasketIterMap p n (lastCoord (Nat.zero_le k) w).1 x y, pow_succ, mul_assoc]

private lemma ambSubStageMap_injective (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (ω : ℕ → NonemptySubsets (Fin n → Fin 3)) {k : ℕ}
    (w : StageWord (fun j ↦ ↥(ω j).1) 0 k) :
    Function.Injective (ambSubStageMap p n ω w) := fun x y hxy ↦ by
  have hd := dist_ambSubStageMap p n ω w x y
  rw [hxy, dist_self] at hd
  exact dist_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left (by positivity))

private lemma mapsTo_ambSubStageMap_triangle (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (ω : ℕ → NonemptySubsets (Fin n → Fin 3)) :
    ∀ {k : ℕ} (w : StageWord (fun j ↦ ↥(ω j).1) 0 k),
      Set.MapsTo (ambSubStageMap p n ω w) (gasketTriangle p) (gasketTriangle p)
  | 0, _ => fun _ hx ↦ hx
  | k + 1, w =>
    (mapsTo_ambSubStageMap_triangle p n ω (phiVertex (Nat.zero_le k) w)).comp
      (mapsTo_gasketIterMap_gasketTriangle p n (lastCoord (Nat.zero_le k) w).1)

private lemma disjoint_ambSubStageMap_openTriangle {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) (n : ℕ)
    (ω : ℕ → NonemptySubsets (Fin n → Fin 3)) :
    ∀ {k : ℕ} {w₁ w₂ : StageWord (fun j ↦ ↥(ω j).1) 0 k}, w₁ ≠ w₂ →
      Disjoint (ambSubStageMap p n ω w₁ '' gasketOpenTriangle p)
        (ambSubStageMap p n ω w₂ '' gasketOpenTriangle p)
  | 0, w₁, w₂, hw => (hw (Subsingleton.elim w₁ w₂)).elim
  | k + 1, w₁, w₂, hw => by
    dsimp only [ambSubStageMap]
    rw [Set.image_comp, Set.image_comp]
    by_cases hphi : phiVertex (Nat.zero_le k) w₁ = phiVertex (Nat.zero_le k) w₂
    · have hlast : (lastCoord (Nat.zero_le k) w₁).1 ≠ (lastCoord (Nat.zero_le k) w₂).1 := by
        intro hl
        apply hw
        apply (stageWordSnocEquiv (fun j ↦ ↥(ω j).1) k).symm.injective
        exact Prod.ext hphi (Subtype.ext hl)
      rw [hphi]
      refine Set.disjoint_left.mpr ?_
      rintro z ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have heq := ambSubStageMap_injective p n ω (phiVertex (Nat.zero_le k) w₂) hab
      exact Set.disjoint_left.mp (disjoint_gasketIterMap_image_gasketOpenTriangle hL hp hlast)
        ha (heq ▸ hb)
    · exact (disjoint_ambSubStageMap_openTriangle hL hp n ω hphi).mono
        (Set.image_mono (mapsTo_gasketIterMap_gasketOpenTriangle hL hp n _).image_subset)
        (Set.image_mono (mapsTo_gasketIterMap_gasketOpenTriangle hL hp n _).image_subset)

private lemma surjective_of_sim_euclid2 {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : 0 < α) (hf : ∀ x y, dist (f x) (f y) = α * dist x y) :
    Function.Surjective f := by
  let E := EuclideanSpace ℝ (Fin 2)
  let g₀ : E → E := fun x ↦ α⁻¹ • f x - α⁻¹ • f 0
  have hg₀_sub : ∀ x y : E, ‖g₀ x - g₀ y‖ = ‖x - y‖ := fun x y ↦ by
    have hsub : g₀ x - g₀ y = α⁻¹ • (f x - f y) := by
      dsimp only [g₀]; rw [sub_sub_sub_cancel_right, smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le), ← dist_eq_norm, hf,
      dist_eq_norm, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  have hg₀_norm : ∀ x : E, ‖g₀ x‖ = ‖x‖ := fun x ↦ by
    have h0 : g₀ 0 = 0 := sub_self _
    simpa [h0] using hg₀_sub x 0
  have hg₀_inner : ∀ x y : E, inner ℝ (g₀ x) (g₀ y) = inner ℝ x y := fun x y ↦ by
    have h1 := norm_sub_sq_real (g₀ x) (g₀ y)
    have h2 := norm_sub_sq_real x y
    rw [hg₀_sub, hg₀_norm, hg₀_norm] at h1; linarith
  let T : E →ₗ[ℝ] E :=
    { toFun := g₀
      map_add' := fun x y ↦ by
        rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hg₀_inner]
        ring
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hg₀_inner]
        ring }
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp <|
    fun x₁ x₂ hx ↦ sub_eq_zero.mp <| norm_eq_zero.mp <| by
      rw [← hg₀_norm (x₁ - x₂)]; change ‖T (x₁ - x₂)‖ = 0; rw [map_sub, hx, sub_self, norm_zero]
  intro y
  obtain ⟨v, hv⟩ := hT_surj (α⁻¹ • y - α⁻¹ • f 0)
  refine ⟨v, ?_⟩
  have hgv : α⁻¹ • f v = α⁻¹ • y := sub_left_inj.mp hv
  calc f v = α • (α⁻¹ • f v) := by rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
    _ = α • (α⁻¹ • y) := by rw [hgv]
    _ = y := by rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]

private lemma ball_subset_image_ambSubStageMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (ω : ℕ → NonemptySubsets (Fin n → Fin 3)) {k : ℕ}
    (w : StageWord (fun j ↦ ↥(ω j).1) 0 k) (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} :
    Metric.ball (ambSubStageMap p n ω w x₀) (((1 / 2 : ℝ) ^ n) ^ k * r) ⊆
      ambSubStageMap p n ω w '' Metric.ball x₀ r := by
  have hα : 0 < ((1 / 2 : ℝ) ^ n) ^ k := by positivity
  intro z hz
  obtain ⟨x, rfl⟩ := surjective_of_sim_euclid2 hα (dist_ambSubStageMap p n ω w) z
  refine ⟨x, ?_, rfl⟩
  rw [Metric.mem_ball, dist_ambSubStageMap] at hz
  exact Metric.mem_ball.mpr (lt_of_mul_lt_mul_left hz hα.le)

private lemma isOpenMap_ambSubStageMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (ω : ℕ → NonemptySubsets (Fin n → Fin 3)) {k : ℕ}
    (w : StageWord (fun j ↦ ↥(ω j).1) 0 k) :
    IsOpenMap (ambSubStageMap p n ω w) := fun U hU ↦
  Metric.isOpen_iff.mpr <| by
    rintro _ ⟨x, hxU, rfl⟩
    obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
    exact ⟨((1 / 2 : ℝ) ^ n) ^ k * r, mul_pos (by positivity) hr0,
      (ball_subset_image_ambSubStageMap p n ω w x).trans (Set.image_mono hrU)⟩

/-! ### 3. Upper box-counting bound and Frostman lower bound for codimension-1 sub-IFS -/

private lemma natCard_stageWord_codimOne {n : ℕ} (hn : 1 ≤ n)
    {ω : ℕ → NonemptySubsets (Fin n → Fin 3)}
    (hω : ∀ j : ℕ, ω j ∈ codimOneFinset n hn) :
    ∀ k : ℕ, Nat.card (StageWord (fun j ↦ ↥(ω j).1) 0 k) = (3 ^ n - 1) ^ k
  | 0 => by
    have _ : Unique (StageWord (fun j ↦ ↥(ω j).1) 0 0) :=
      ⟨⟨fun r ↦ Fin.elim0 r⟩, fun f ↦ funext fun r ↦ Fin.elim0 r⟩
    rw [Nat.card_unique, pow_zero]
  | k + 1 => by
    let I := fun j : ℕ ↦ ↥(ω j).1
    have hcard_Ik : Nat.card (I k) = 3 ^ n - 1 := by
      rw [Nat.card_coe_set_eq]
      exact (mem_codimOneFinset_iff hn).mp (hω k)
    rw [← Nat.card_congr (stageWordSnocEquiv I k), Nat.card_prod,
      natCard_stageWord_codimOne hn hω k, hcard_Ik, pow_succ]

private lemma exists_cylinder_eq_prefixWord {I : ℕ → Type*} :
    ∀ (m : ℕ) (w : StageWord I 0 m),
      ∃ t : ∀ j : ℕ, Set (I j),
        (∀ j ∈ Finset.range m, ∃ a : I j, t j = {a}) ∧
        {τ : ∀ j : ℕ, I j | prefixWord τ m = w} = ((Finset.range m : Finset ℕ) : Set ℕ).pi t
  | 0, w => by
    refine ⟨fun _ ↦ Set.univ, fun _ hj ↦ (Finset.notMem_empty _ hj).elim, ?_⟩
    have _ : Subsingleton (StageWord I 0 0) := ⟨fun f g ↦ funext fun r ↦ Fin.elim0 r⟩
    ext τ
    simp [Subsingleton.elim (prefixWord τ 0) w]
  | m + 1, w => by
    obtain ⟨t₀, ht₀_sing, ht₀_eq⟩ := exists_cylinder_eq_prefixWord m (phiVertex (Nat.zero_le m) w)
    classical
    let t : ∀ j : ℕ, Set (I j) := fun j ↦
      if h : j = m then {h ▸ lastCoord (Nat.zero_le m) w} else t₀ j
    have ht_eq : t m = {lastCoord (Nat.zero_le m) w} := by simp [t]
    have ht_ne : ∀ j, j ≠ m → t j = t₀ j := fun j hne ↦ by simp [t, hne]
    refine ⟨t, fun j hj ↦ ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) with hlt | hjm
      · rw [ht_ne j (Nat.ne_of_lt hlt)]
        exact ht₀_sing j (Finset.mem_range.mpr hlt)
      · rw [hjm, ht_eq]
        exact ⟨lastCoord (Nat.zero_le m) w, rfl⟩
    · ext τ
      have hw_iff : prefixWord τ (m + 1) = w ↔
          prefixWord τ m = phiVertex (Nat.zero_le m) w ∧ τ m = lastCoord (Nat.zero_le m) w := by
        rw [← (stageWordSnocEquiv I m).symm.apply_eq_iff_eq]
        change (phiVertex (Nat.zero_le m) (prefixWord τ (m + 1)),
          lastCoord (Nat.zero_le m) (prefixWord τ (m + 1))) =
          (phiVertex (Nat.zero_le m) w, lastCoord (Nat.zero_le m) w) ↔ _
        rw [phiVertex_prefixWord, lastCoord_prefixWord, Prod.mk.injEq]
      have hmem_iff := Set.ext_iff.mp ht₀_eq τ
      simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_pi, Set.mem_Iio] at hmem_iff ⊢
      rw [hw_iff, hmem_iff]
      constructor
      · rintro ⟨hprev, hlast⟩ j hj
        by_cases hjm : j = m
        · subst j; rw [ht_eq]; exact Set.mem_singleton_iff.mpr hlast
        · rw [ht_ne j hjm]; exact hprev j (by omega)
      · intro hall
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · have hj' := hall j (Nat.lt_succ_of_lt hj)
          rwa [ht_ne j (Nat.ne_of_lt hj)] at hj'
        · have hm' := hall m (Nat.lt_succ_self m)
          rw [ht_eq] at hm'
          exact Set.mem_singleton_iff.mp hm'

private lemma upperBoxDim_sierpinskiSubLimitSet_le {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) {n : ℕ} (hn : 1 ≤ n)
    {ω : ℕ → NonemptySubsets (Fin n → Fin 3)}
    (hω : ∀ j : ℕ, ω j ∈ codimOneFinset n hn) :
    Metric.upperBoxDim (sierpinskiSubLimitSet p hn ω) ≤
      ENNReal.ofReal (sierpinskiCodimOneDim n) := by
  classical
  rw [sierpinskiSubLimitSet_def]
  let I := fun j : ℕ ↦ ↥(ω j).1
  have _ : ∀ j, Nonempty (I j) := fun j ↦ (ω j).2.to_subtype
  have _ : ∀ j, Finite (I j) := fun _ ↦ Set.toFinite _
  let Φ := NonautonomousIFS.subIFS (isHyperbolicIFSWith_gasketTriangleIterMap p hn) ω
  let J : Set (EuclideanSpace ℝ (Fin 2)) := Subtype.val '' Φ.limitSet
  have hs0 : 0 ≤ sierpinskiCodimOneDim n := (sierpinskiCodimOneDim_pos hn).le
  let s : ℝ≥0 := Real.toNNReal (sierpinskiCodimOneDim n)
  have hs_coe : (s : ℝ) = sierpinskiCodimOneDim n := Real.coe_toNNReal _ hs0
  have hs_enn : (s : ℝ≥0∞) = ENNReal.ofReal (sierpinskiCodimOneDim n) :=
    ENNReal.ofReal_coe_nnreal.symm.trans (congrArg ENNReal.ofReal hs_coe)
  rw [← hs_enn]
  let ρ : ℝ := (1 / 2 : ℝ) ^ n
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  let D : ℝ := L + 1
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  let C : ℝ≥0 := Real.toNNReal ((D / ρ) ^ (s : ℝ))
  have hJ_bdd : Bornology.IsBounded J :=
    (Φ.isCompact_limitSet.image continuous_subtype_val).isBounded
  refine Metric.upperBoxDim_le_of_hasBoxScaling (C := C) ⟨hJ_bdd, ?_⟩
  intro ε hε0 hε1
  let u : ℝ := (ε : ℝ) / D
  have hu : u ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (NNReal.coe_pos.mpr hε0) hD0,
     (div_le_one hD0).mpr ((NNReal.coe_le_coe.mpr hε1).trans hD1)⟩
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_pow_scale_sandwich hρ0 hρ1 hu
  let _ : Fintype (StageWord I 0 m) := Fintype.ofFinite (StageWord I 0 m)
  obtain ⟨ym, hym⟩ := Φ.shiftedLimitSet_nonempty m
  let Nset : Finset (EuclideanSpace ℝ (Fin 2)) :=
    Finset.univ.image fun w : StageWord I 0 m ↦ (Φ.stageMap w ym).1
  have hN_sub : (Nset : Set (EuclideanSpace ℝ (Fin 2))) ⊆ J := by
    rw [Finset.coe_image]
    rintro _ ⟨w, -, rfl⟩
    refine ⟨Φ.stageMap w ym, ?_, rfl⟩
    rw [← Φ.shiftedLimitSet_zero]
    exact Φ.stagePiece_subset_shiftedLimitSet (Nat.zero_le m) w
      (by rw [Φ.stagePiece_def]; exact ⟨ym, hym, rfl⟩)
  have hN_cov : Metric.IsCover ε J (Nset : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : z ∈ Φ.shiftedLimitSet 0 := by rw [Φ.shiftedLimitSet_zero]; exact hz
    rw [Φ.shiftedLimitSet_eq_iUnion_stagePiece (Nat.zero_le m)] at hz0
    obtain ⟨w, hwz⟩ := Set.mem_iUnion.mp hz0
    rw [Φ.stagePiece_def] at hwz
    obtain ⟨y, hy, rfl⟩ := hwz
    refine Set.mem_iUnion₂.mpr ⟨(Φ.stageMap w ym).1,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ w)), ?_⟩
    rw [Metric.mem_closedBall, coe_subIFS_stageMap p hn ω w y, coe_subIFS_stageMap p hn ω w ym,
      dist_ambSubStageMap]
    have hdist_L : dist y.1 ym.1 ≤ D :=
      (dist_le_of_mem_gasketTriangle hL hp y.2 ym.2).trans (by linarith)
    calc ρ ^ m * dist y.1 ym.1 ≤ u * D := mul_le_mul hm_hi.le hdist_L dist_nonneg hu.1.le
      _ = (ε : ℝ) := div_mul_cancel₀ _ hD0.ne'
  have hcov_card : (Metric.coveringNumber ε J : ℝ≥0∞) ≤ ((3 ^ n - 1) ^ m : ℕ) := by
    have h1 := ENat.toENNReal_mono (hN_cov.coveringNumber_le_encard hN_sub)
    rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at h1
    exact h1.trans (Nat.cast_le.mpr
      (Finset.card_image_le.trans_eq (by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_stageWord_codimOne hn hω m])))
  have hcard_real : (((3 ^ n - 1) ^ m : ℕ) : ℝ) ≤ (C : ℝ) * ((ε : ℝ)⁻¹ ^ (s : ℝ)) := by
    have hN_eq : (((3 ^ n - 1) ^ m : ℕ) : ℝ) = (ρ ^ m) ^ (-(s : ℝ)) := by
      rw [Nat.cast_pow, hs_coe, ← rpow_neg_sierpinskiCodimOneDim_eq_card hn,
        ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hρ0.le]
      ring_nf
    have hC_real : (C : ℝ) = (D / ρ) ^ (s : ℝ) :=
      Real.coe_toNNReal _ (Real.rpow_nonneg (div_nonneg hD0.le hρ0.le) _)
    rw [hN_eq, hC_real]
    have hρu_pos : 0 < ρ * u := mul_pos hρ0 hu.1
    have hmono : (ρ ^ m) ^ (-(s : ℝ)) ≤ (ρ * u) ^ (-(s : ℝ)) := by
      rw [Real.rpow_neg (pow_nonneg hρ0.le m), Real.rpow_neg hρu_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hρu_pos _)
        (Real.rpow_le_rpow hρu_pos.le hm_lo s.coe_nonneg)
    refine hmono.trans_eq ?_
    calc (ρ * u) ^ (-(s : ℝ))
        = ((ρ * u)⁻¹) ^ (s : ℝ) := by rw [Real.rpow_neg hρu_pos.le, Real.inv_rpow hρu_pos.le]
      _ = ((D / ρ) * (ε : ℝ)⁻¹) ^ (s : ℝ) := by
          congr 1; dsimp only [u]; field_simp [hρ0.ne', hD0.ne']
      _ = (D / ρ) ^ (s : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) :=
          Real.mul_rpow (div_nonneg hD0.le hρ0.le) (inv_nonneg.mpr (NNReal.coe_nonneg ε))
  refine hcov_card.trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine (ENNReal.ofReal_le_ofReal hcard_real).trans_eq ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C),
    ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (NNReal.coe_pos.mpr hε0)),
    ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.mpr hε0), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul,
    ENNReal.coe_rpow_of_nonneg _ s.coe_nonneg, ENNReal.coe_inv hε0.ne']

private lemma card_active_stageWords_le {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) {n : ℕ}
    (ω : ℕ → NonemptySubsets (Fin n → Fin 3))
    {x₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (hball_sub : Metric.ball x₀ r₁ ⊆ gasketOpenTriangle p)
    (hsub_ball : gasketTriangle p ⊆ Metric.closedBall x₀ r₂)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) {m : ℕ}
    (hm_lo : (1 / 2 : ℝ) ^ n * u ≤ ((1 / 2 : ℝ) ^ n) ^ m)
    (hm_hi : ((1 / 2 : ℝ) ^ n) ^ m < u)
    (x : EuclideanSpace ℝ (Fin 2))
    [Fintype (StageWord (fun j ↦ ↥(ω j).1) 0 m)] :
    let _ : DecidablePred (fun w : StageWord (fun j ↦ ↥(ω j).1) 0 m ↦
      (ambSubStageMap p n ω w '' gasketTriangle p ∩ Metric.closedBall x u).Nonempty) :=
      Classical.decPred _
    (((Finset.univ : Finset (StageWord (fun j ↦ ↥(ω j).1) 0 m)).filter fun w ↦
        (ambSubStageMap p n ω w '' gasketTriangle p ∩ Metric.closedBall x u).Nonempty).card : ℝ) ≤
      ((1 + 2 * r₂) / (r₁ * (1 / 2 : ℝ) ^ n)) ^ 2 := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let ρ : ℝ := (1 / 2 : ℝ) ^ n
  have hρ0 : 0 < ρ := by positivity
  have hr₂0 : 0 < r₂ := hr₁.trans_le hr₁₂
  set W_act := (Finset.univ : Finset (StageWord (fun j ↦ ↥(ω j).1) 0 m)).filter fun w ↦
    (ambSubStageMap p n ω w '' gasketTriangle p ∩ Metric.closedBall x u).Nonempty
  have hcov_big : ∀ w ∈ W_act,
      ambSubStageMap p n ω w '' gasketOpenTriangle p ⊆ Metric.ball x ((1 + 2 * r₂) * u) := by
    rintro w hw z ⟨y, hyV, rfl⟩
    obtain ⟨z₀, ⟨y₀, hy₀, rfl⟩, hz₀⟩ := (Finset.mem_filter.mp hw).2
    have hy_ball : dist y x₀ ≤ r₂ :=
      Metric.mem_closedBall.mp (hsub_ball (gasketOpenTriangle_subset p hyV))
    have hy₀_ball : dist y₀ x₀ ≤ r₂ := Metric.mem_closedBall.mp (hsub_ball hy₀)
    have hyy₀ : dist y y₀ ≤ 2 * r₂ := by
      have htri := dist_triangle y x₀ y₀
      rw [dist_comm x₀ y₀] at htri; linarith
    rw [Metric.mem_ball]
    calc dist (ambSubStageMap p n ω w y) x
        ≤ dist (ambSubStageMap p n ω w y) (ambSubStageMap p n ω w y₀) +
            dist (ambSubStageMap p n ω w y₀) x := dist_triangle _ _ _
      _ = ρ ^ m * dist y y₀ + dist (ambSubStageMap p n ω w y₀) x := by rw [dist_ambSubStageMap]
      _ < u * (2 * r₂) + u := by
          have h1 : ρ ^ m * dist y y₀ < u * (2 * r₂) := by
            rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist y y₀) with hd0 | hd_pos
            · rw [← hd0, mul_zero]; exact mul_pos hu.1 (by linarith)
            · calc ρ ^ m * dist y y₀ < u * dist y y₀ :=
                    mul_lt_mul_of_pos_right hm_hi hd_pos
                _ ≤ u * (2 * r₂) := mul_le_mul_of_nonneg_left hyy₀ hu.1.le
          linarith [Metric.mem_closedBall.mp hz₀]
      _ = (1 + 2 * r₂) * u := by ring
  have hsub_small : ∀ w ∈ W_act,
      Metric.ball (ambSubStageMap p n ω w x₀) (r₁ * (ρ * u)) ⊆
        ambSubStageMap p n ω w '' gasketOpenTriangle p := fun w _ ↦ by
    refine (Metric.ball_subset_ball (mul_le_mul_of_nonneg_left hm_lo hr₁.le)).trans ?_
    rw [mul_comm r₁ (ρ ^ m)]
    exact (ball_subset_image_ambSubStageMap p n ω w x₀).trans (Set.image_mono hball_sub)
  have hpw : (W_act : Set (StageWord (fun j ↦ ↥(ω j).1) 0 m)).PairwiseDisjoint
      fun w ↦ ambSubStageMap p n ω w '' gasketOpenTriangle p :=
    fun _ _ _ _ hne ↦ disjoint_ambSubStageMap_openTriangle hL hp n ω hne
  have hvol_pos : 0 < volume (Metric.ball (0 : E) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hvol_top : volume (Metric.ball (0 : E) 1) < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hsum_le :
      (W_act.card : ℝ≥0∞) * (ENNReal.ofReal ((r₁ * (ρ * u)) ^ 2) *
        volume (Metric.ball (0 : E) 1)) ≤
      ENNReal.ofReal (((1 + 2 * r₂) * u) ^ 2) * volume (Metric.ball (0 : E) 1) := by
    calc (W_act.card : ℝ≥0∞) * (ENNReal.ofReal ((r₁ * (ρ * u)) ^ 2) *
            volume (Metric.ball (0 : E) 1))
        = ∑ _w ∈ W_act,
            ENNReal.ofReal ((r₁ * (ρ * u)) ^ 2) * volume (Metric.ball (0 : E) 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ W_act, volume (ambSubStageMap p n ω w '' gasketOpenTriangle p) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hball := Measure.addHaar_ball (volume : Measure E)
            (ambSubStageMap p n ω w x₀) (mul_nonneg hr₁.le (mul_nonneg hρ0.le hu.1.le))
          rw [finrank_euclideanSpace_fin] at hball
          exact hball.symm.trans_le (measure_mono (hsub_small w hw))
      _ = volume (⋃ w ∈ W_act, ambSubStageMap p n ω w '' gasketOpenTriangle p) :=
          (measure_biUnion_finset hpw fun w _ ↦
            (isOpenMap_ambSubStageMap p n ω w _ (isOpen_gasketOpenTriangle p)).measurableSet).symm
      _ ≤ volume (Metric.ball x ((1 + 2 * r₂) * u)) := measure_mono (Set.iUnion₂_subset hcov_big)
      _ = ENNReal.ofReal (((1 + 2 * r₂) * u) ^ 2) * volume (Metric.ball (0 : E) 1) := by
          have hball := Measure.addHaar_ball (volume : Measure E) x
            (r := (1 + 2 * r₂) * u) (mul_nonneg (by linarith) hu.1.le)
          rwa [finrank_euclideanSpace_fin] at hball
  rw [← mul_assoc] at hsum_le
  have hcard_enn := (ENNReal.mul_le_mul_iff_left hvol_pos.ne' hvol_top.ne).mp hsum_le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (pow_nonneg (mul_nonneg (by linarith) hu.1.le) 2)] at hcard_enn
  have hu2_pos : 0 < u ^ 2 := pow_pos hu.1 2
  have hden_pos : 0 < (r₁ * ρ) ^ 2 := pow_pos (mul_pos hr₁ hρ0) 2
  have hno_u : (W_act.card : ℝ) * (r₁ * ρ) ^ 2 ≤ (1 + 2 * r₂) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hu2_pos
    calc ((W_act.card : ℝ) * (r₁ * ρ) ^ 2) * u ^ 2
        = (W_act.card : ℝ) * (r₁ * (ρ * u)) ^ 2 := by ring
      _ ≤ ((1 + 2 * r₂) * u) ^ 2 := hcard_enn
      _ = (1 + 2 * r₂) ^ 2 * u ^ 2 := by ring
  rw [div_pow]
  exact (le_div_iff₀ hden_pos).mpr hno_u

private lemma dimH_sierpinskiSubLimitSet_ge {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) {n : ℕ} (hn : 1 ≤ n)
    {ω : ℕ → NonemptySubsets (Fin n → Fin 3)}
    (hω : ∀ j : ℕ, ω j ∈ codimOneFinset n hn) :
    ENNReal.ofReal (sierpinskiCodimOneDim n) ≤ dimH (sierpinskiSubLimitSet p hn ω) := by
  classical
  rw [sierpinskiSubLimitSet_def]
  let E := EuclideanSpace ℝ (Fin 2)
  let I := fun j : ℕ ↦ ↥(ω j).1
  have _ : ∀ j, Nonempty (I j) := fun j ↦ (ω j).2.to_subtype
  have _ : ∀ j, Finite (I j) := fun _ ↦ Set.toFinite _
  let _ : ∀ j, Fintype (I j) := fun j ↦ Fintype.ofFinite (I j)
  let _ : ∀ j, MeasurableSpace (I j) := fun _ ↦ ⊤
  have _ : ∀ j, DiscreteMeasurableSpace (I j) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let Φ := NonautonomousIFS.subIFS (isHyperbolicIFSWith_gasketTriangleIterMap p hn) ω
  let J : Set E := Subtype.val '' Φ.limitSet
  let s : ℝ := sierpinskiCodimOneDim n
  have hs_pos : 0 < s := sierpinskiCodimOneDim_pos hn
  let ρ : ℝ := (1 / 2 : ℝ) ^ n
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  let N : ℕ := 3 ^ n - 1
  have hcard_I : ∀ j, Fintype.card (I j) = N := fun j ↦ by
    rw [Set.fintypeCard_eq_ncard]
    exact (mem_codimOneFinset_iff hn).mp (hω j)
  have hN_pos : 0 < N := by rw [← hcard_I 0]; exact Fintype.card_pos
  let μStage : ∀ j : ℕ, Measure (I j) := fun j ↦ Measure.uniformOfFinset Finset.univ
  have _ : ∀ j, IsProbabilityMeasure (μStage j) := fun j ↦ by
    refine ⟨?_⟩
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, hcard_I j]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr hN_pos.ne') (ENNReal.natCast_ne_top _)
  let ν : Measure (∀ j : ℕ, I j) := Measure.infinitePi μStage
  let π : (∀ j : ℕ, I j) → E := fun τ ↦ (Φ.codingMap τ).1
  let z₀ : ↥(gasketTriangle p) := ⟨p 0, vertex_mem_gasketTriangle p 0⟩
  have hπ_meas : Measurable π := by
    let approx : ℕ → (∀ j : ℕ, I j) → E := fun m τ ↦ (Φ.stageMap (prefixWord τ m) z₀).1
    have happrox_meas : ∀ m, Measurable (approx m) := fun m ↦ by
      let _ : Fintype (StageWord I 0 m) := Fintype.ofFinite (StageWord I 0 m)
      intro S _
      have hpre : approx m ⁻¹' S =
          ⋃ w ∈ (Finset.univ : Finset (StageWord I 0 m)).filter
              (fun w ↦ (Φ.stageMap w z₀).1 ∈ S),
            {τ : ∀ j : ℕ, I j | prefixWord τ m = w} := by
        ext τ; simp [approx]
      rw [hpre]
      refine Finset.measurableSet_biUnion _ fun w _ ↦ ?_
      obtain ⟨t, _, hset_eq⟩ := exists_cylinder_eq_prefixWord m w
      rw [hset_eq]
      exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ trivial
    refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun τ ↦ ?_)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend : Tendsto (fun m : ℕ ↦ ρ ^ m * L) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const L
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    refine ⟨M, fun m hm ↦ ?_⟩
    have hc := Φ.codingMap_eq_stageMap_shift τ m
    dsimp only [approx, π]
    rw [hc, coe_subIFS_stageMap p hn ω (prefixWord τ m),
      coe_subIFS_stageMap p hn ω (prefixWord τ m), dist_ambSubStageMap]
    exact (mul_le_mul_of_nonneg_left
      (dist_le_of_mem_gasketTriangle hL hp z₀.2 ((Φ.shift m).codingMap (tailCode τ m)).2)
      (pow_nonneg hρ0.le m)).trans_lt (hM m hm)
  let μ : Measure E := ν.map π
  have hJ_meas : MeasurableSet J :=
    (Φ.isCompact_limitSet.image continuous_subtype_val).measurableSet
  have hμ_J : μ J ≠ 0 := by
    have hpre : π ⁻¹' J = Set.univ := Set.eq_univ_iff_forall.mpr fun τ ↦
      ⟨Φ.codingMap τ, Φ.codingMap_mem_limitSet τ, rfl⟩
    rw [Measure.map_apply hπ_meas hJ_meas, hpre, measure_univ]
    exact one_ne_zero
  obtain ⟨x₀, hx₀V⟩ := gasketOpenTriangle_nonempty hL hp
  obtain ⟨r₁, hr₁, hball_sub⟩ := Metric.isOpen_iff.mp (isOpen_gasketOpenTriangle p) x₀ hx₀V
  obtain ⟨R₀, hR₀⟩ := (isCompact_gasketTriangle p).isBounded.subset_ball x₀
  let r₂ : ℝ := max R₀ r₁
  have hr₁₂ : r₁ ≤ r₂ := le_max_right R₀ r₁
  have hsub_ball : gasketTriangle p ⊆ Metric.closedBall x₀ r₂ :=
    hR₀.trans ((Metric.ball_subset_ball (le_max_left R₀ r₁)).trans Metric.ball_subset_closedBall)
  let C_real : ℝ := max 1 (((1 + 2 * r₂) / (r₁ * ρ)) ^ 2)
  have hC1 : 1 ≤ C_real := le_max_left 1 _
  let C : ℝ≥0∞ := ENNReal.ofReal C_real
  have hcyl_mass : ∀ (m : ℕ) (w : StageWord I 0 m),
      ν {τ : ∀ j : ℕ, I j | prefixWord τ m = w} = ENNReal.ofReal ((ρ ^ m) ^ s) := fun m w ↦ by
    obtain ⟨t, ht_sing, hset_eq⟩ := exists_cylinder_eq_prefixWord m w
    rw [hset_eq, Measure.infinitePi_pi μStage (fun j _ ↦ trivial)]
    have hterm : ∀ j ∈ Finset.range m, μStage j (t j) = ((N : ℝ≥0∞))⁻¹ := fun j hj ↦ by
      obtain ⟨a, ha⟩ := ht_sing j hj
      rw [ha]
      dsimp only [μStage]
      rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a),
        Finset.card_univ, hcard_I j]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
    have hrhs : (ρ ^ m) ^ s = ((N : ℝ)⁻¹) ^ m := by
      rw [← Real.rpow_natCast ρ m, ← Real.rpow_mul hρ0.le, mul_comm (m : ℝ) s,
        Real.rpow_mul hρ0.le, Real.rpow_natCast, rpow_sierpinskiCodimOneDim_eq_inv hn]
    rw [hrhs, ENNReal.ofReal_pow (inv_nonneg.mpr (Nat.cast_nonneg N)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hN_pos), ENNReal.ofReal_natCast]
  have hball_pos : ∀ (x : E) (u : ℝ), u ∈ Ioc (0 : ℝ) 1 →
      μ (Metric.closedBall x u) ≤ C * ENNReal.ofReal u ^ s := fun x u hu ↦ by
    obtain ⟨m, hm_lo, hm_hi⟩ := exists_pow_scale_sandwich hρ0 hρ1 hu
    let _ : Fintype (StageWord I 0 m) := Fintype.ofFinite _
    set W_act := (Finset.univ : Finset (StageWord I 0 m)).filter fun w ↦
      (ambSubStageMap p n ω w '' gasketTriangle p ∩ Metric.closedBall x u).Nonempty
    have hcov_cyl : π ⁻¹' Metric.closedBall x u ⊆
        ⋃ w ∈ W_act, {τ : ∀ j : ℕ, I j | prefixWord τ m = w} := fun τ hτ ↦ by
      let w := prefixWord τ m
      have hw_act : w ∈ W_act := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨π τ, ?_, hτ⟩⟩
        have hc := Φ.codingMap_eq_stageMap_shift τ m
        dsimp only [π]
        rw [hc, coe_subIFS_stageMap p hn ω w]
        exact ⟨_, ((Φ.shift m).codingMap (tailCode τ m)).2, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨w, hw_act, rfl⟩
    have hcard := card_active_stageWords_le hL hp ω hr₁ hr₁₂ hball_sub hsub_ball
      hu hm_lo hm_hi x
    calc μ (Metric.closedBall x u)
        = ν (π ⁻¹' Metric.closedBall x u) := Measure.map_apply hπ_meas measurableSet_closedBall
      _ ≤ ν (⋃ w ∈ W_act, {τ : ∀ j : ℕ, I j | prefixWord τ m = w}) := measure_mono hcov_cyl
      _ ≤ ∑ w ∈ W_act, ν {τ : ∀ j : ℕ, I j | prefixWord τ m = w} := measure_biUnion_finset_le _ _
      _ = ∑ _w ∈ W_act, ENNReal.ofReal ((ρ ^ m) ^ s) :=
          Finset.sum_congr rfl fun w _ ↦ hcyl_mass m w
      _ ≤ ∑ _w ∈ W_act, ENNReal.ofReal u ^ s :=
          Finset.sum_le_sum fun _ _ ↦ by
            rw [ENNReal.ofReal_rpow_of_pos hu.1]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (pow_nonneg hρ0.le m) hm_hi.le hs_pos.le)
      _ = ENNReal.ofReal (W_act.card : ℝ) * ENNReal.ofReal u ^ s := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]
      _ ≤ C * ENNReal.ofReal u ^ s :=
          mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (hcard.trans (le_max_right 1 _))) zero_le
  have hFrost : IsFrostmanMeasure μ s C 1 := by
    refine isFrostmanMeasure_of_closedBall_le zero_lt_one ENNReal.ofReal_ne_top fun x ρ₀ hρ₀1 ↦ ?_
    rcases eq_or_ne ρ₀ 0 with rfl | hρ₀_ne
    · simp only [NNReal.coe_zero, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hs_pos, mul_zero]
      have hlim :
          Tendsto (fun k : ℕ ↦ C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ s) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))) atTop (𝓝 0) := by
          have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
              (tendsto_add_atTop_nat 1)
          rw [← ENNReal.ofReal_zero]
          exact (ENNReal.continuous_ofReal.tendsto 0).comp hpow
        have h2 :
            Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ s) atTop (𝓝 0) := by
          simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hs_pos] using
            ((ENNReal.continuous_rpow_const (y := s)).tendsto 0).comp h1
        simpa using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦ ?_
      have hu_mem : (1 / 2 : ℝ) ^ (k + 1) ∈ Ioc (0 : ℝ) 1 :=
        ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      exact (measure_mono (Metric.closedBall_subset_closedBall hu_mem.1.le)).trans
        (hball_pos x _ hu_mem)
    · rw [← ENNReal.ofReal_coe_nnreal]
      exact hball_pos x (ρ₀ : ℝ)
        ⟨NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hρ₀_ne), NNReal.coe_le_coe.mpr hρ₀1⟩
  exact hFrost.ofReal_le_dimH hμ_J

/-! ### 4. Main deterministic, probabilistic, and asymptotic theorems (Example 2.5 & Remark 1.4) -/

/-- **Exact Hausdorff dimension of every codimension-1 gasket sub-IFS (`arXivVer2.tex`,
L612–615)**: for any equilateral triangle `p` of side length `L > 0`, any `n ≥ 1`, and any
sequence `ω` with `ω j ∈ codimOneFinset n hn` (`#(ω j) = 3^n - 1`) for all `j : ℕ`,
$\dim_{\mathrm{H}}(J(\omega)) = \log(3^n - 1) / \log(2^n)$. -/
theorem dimH_sierpinskiSubLimitSet_of_forall_mem_codimOneFinset
    {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {n : ℕ} (hn : 1 ≤ n) {ω : ℕ → NonemptySubsets (Fin n → Fin 3)}
    (hω : ∀ j : ℕ, ω j ∈ codimOneFinset n hn) :
    dimH (sierpinskiSubLimitSet p hn ω) = ENNReal.ofReal (sierpinskiCodimOneDim n) :=
  le_antisymm
    ((Metric.dimH_le_lowerBoxDim _).trans
      ((Metric.lowerBoxDim_le_upperBoxDim _).trans
        (upperBoxDim_sierpinskiSubLimitSet_le hL hp hn hω)))
    (dimH_sierpinskiSubLimitSet_ge hL hp hn hω)

/-- Almost surely under `Measure.infinitePi (fun _ : ℕ ↦ codimOneUniformMeasure n hn)`, every stage
subset `ω j` belongs to `codimOneFinset n hn`. -/
theorem ae_forall_mem_codimOneFinset {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (NonemptySubsets (Fin n → Fin 3))]
    [DiscreteMeasurableSpace (NonemptySubsets (Fin n → Fin 3))] :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ codimOneUniformMeasure n hn),
      ∀ j : ℕ, ω j ∈ codimOneFinset n hn := by
  rw [ae_all_iff]
  intro j
  rw [ae_iff]
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ codimOneUniformMeasure n hn) j
  have hpre : {ω : ℕ → NonemptySubsets (Fin n → Fin 3) | ω j ∉ codimOneFinset n hn} =
      (Function.eval j) ⁻¹' ((codimOneFinset n hn : Set _)ᶜ) := rfl
  rw [hpre,
    hmp.measure_preimage (DiscreteMeasurableSpace.forall_measurableSet _).nullMeasurableSet,
    codimOneUniformMeasure_def, Measure.uniformOfFinset_apply]
  simp

/-- **Full Example 2.5 (`arXivVer2.tex`, L610–615)**: under i.i.d. uniform selection from
$\mathcal{P}_1(I)$, almost every realization `ω` produces a limit set
`sierpinskiSubLimitSet p hn ω` that is simultaneously **totally disconnected** and of exact
Hausdorff dimension $\log(3^n - 1) / \log(2^n)$. -/
theorem ae_isTotallyDisconnected_and_dimH_sierpinskiSubLimitSet
    {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (NonemptySubsets (Fin n → Fin 3))]
    [DiscreteMeasurableSpace (NonemptySubsets (Fin n → Fin 3))] :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ codimOneUniformMeasure n hn),
      IsTotallyDisconnected (sierpinskiSubLimitSet p hn ω) ∧
        dimH (sierpinskiSubLimitSet p hn ω) =
          ENNReal.ofReal (Real.log ((3 : ℝ) ^ n - 1) / Real.log ((2 : ℝ) ^ n)) := by
  filter_upwards [ae_isTotallyDisconnected_sierpinskiSubLimitSet hL hp hn,
    ae_forall_mem_codimOneFinset hn] with ω htd hmem
  exact ⟨htd, dimH_sierpinskiSubLimitSet_of_forall_mem_codimOneFinset hL hp hn hmem⟩

/-- Asymptotic convergence $\lim_{m \to \infty} \frac{\log(3^{m+1} - 1)}{\log(2^{m+1})} =
\frac{\log 3}{\log 2}$ (`arXivVer2.tex`, L613–615 & Remark 1.4 `L392–394`). -/
theorem tendsto_sierpinskiCodimOneDim_atTop :
    Tendsto (fun m : ℕ ↦ sierpinskiCodimOneDim (m + 1)) atTop
      (𝓝 (Real.log 3 / Real.log 2)) := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hrewrite : (fun m : ℕ ↦ sierpinskiCodimOneDim (m + 1)) =
      fun m : ℕ ↦ (Real.log 3 + Real.log (1 - (1 / 3 : ℝ) ^ (m + 1)) / ((m : ℝ) + 1)) /
        Real.log 2 := by
    funext m
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (m + 1) := by positivity
    have h1_sub_pos : (0 : ℝ) < 1 - (1 / 3 : ℝ) ^ (m + 1) := by
      have hlt : (1 / 3 : ℝ) ^ (m + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
    have hprod : (3 : ℝ) ^ (m + 1) - 1 = (3 : ℝ) ^ (m + 1) * (1 - (1 / 3 : ℝ) ^ (m + 1)) := by
      rw [mul_sub, mul_one, ← mul_pow]; norm_num
    dsimp only [sierpinskiCodimOneDim]
    rw [hprod, Real.log_mul h3_pos.ne' h1_sub_pos.ne', Real.log_pow, Real.log_pow]
    push_cast
    field_simp [hm1_pos.ne', hlog2_ne]
  rw [hrewrite]
  have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 3 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hpow : Tendsto (fun m : ℕ ↦ 1 - (1 / 3 : ℝ) ^ (m + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow0
  have hlog : Tendsto (fun m : ℕ ↦ Real.log (1 - (1 / 3 : ℝ) ^ (m + 1))) atTop (𝓝 0) := by
    rw [← Real.log_one]
    exact (Real.continuousAt_log one_ne_zero).tendsto.comp hpow
  have hinv : Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hquot : Tendsto (fun m : ℕ ↦ Real.log (1 - (1 / 3 : ℝ) ^ (m + 1)) / ((m : ℝ) + 1))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hlog.mul hinv
  simpa using (tendsto_const_nhds.add hquot).div_const (Real.log 2)

/-- **Remark 1.4 (`L392–394`) & Example 2.5 (`L613–615`)**: for every equilateral triangle `p` of
side length `L > 0` and every `ε > 0`, there exist `n ≥ 1` and a sequence `ω` such that
`sierpinskiSubLimitSet p hn ω` is totally disconnected and its Hausdorff dimension lies strictly in
$(\log 3 / \log 2 - \varepsilon,\, \log 3 / \log 2)$. -/
theorem exists_totallyDisconnected_sierpinskiSubLimitSet_dimH_close
    {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (hn : 1 ≤ n) (ω : ℕ → NonemptySubsets (Fin n → Fin 3)) (d : ℝ),
      IsTotallyDisconnected (sierpinskiSubLimitSet p hn ω) ∧
        dimH (sierpinskiSubLimitSet p hn ω) = ENNReal.ofReal d ∧
        Real.log 3 / Real.log 2 - ε < d ∧ d < Real.log 3 / Real.log 2 := by
  have hev := tendsto_sierpinskiCodimOneDim_atTop.eventually
    (Ioo_mem_nhds (by linarith : Real.log 3 / Real.log 2 - ε < Real.log 3 / Real.log 2)
      (by linarith : Real.log 3 / Real.log 2 < Real.log 3 / Real.log 2 + ε))
  obtain ⟨m, hm⟩ := hev.exists
  let n := m + 1
  have hn : 1 ≤ n := Nat.le_add_left 1 m
  let _ : MeasurableSpace (NonemptySubsets (Fin n → Fin 3)) := ⊤
  have _ : DiscreteMeasurableSpace (NonemptySubsets (Fin n → Fin 3)) := ⟨fun _ ↦ trivial⟩
  have hae := ae_isTotallyDisconnected_and_dimH_sierpinskiSubLimitSet hL hp hn
  obtain ⟨ω, htd, hdim⟩ := hae.exists
  exact ⟨n, hn, ω, sierpinskiCodimOneDim n, htd, hdim, hm.1,
    sierpinskiCodimOneDim_lt_log3_div_log2 hn⟩

end Papers.arxiv_2510_23255
