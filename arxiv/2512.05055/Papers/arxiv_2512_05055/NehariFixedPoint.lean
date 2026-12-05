module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "A Nehari
   manifold method for nonvariational problems", arXiv:2512.05055,
   https://arxiv.org/abs/2512.05055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05055.KrasnoselskiiLadyzhenskii
public import Papers.arxiv_2512_05055.NehariGeometry

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2.1: Nehari Fixed-Point, Localization, Dual Minimum, and Multiplicity Theorems

This module formalizes the existence, localization, nonlinear-alternative, radial-minimum, and
multiplicity results of Section 2.1 of Radu Precup and Andrei Stan,
*A Nehari manifold method for nonvariational problems* (`arXiv:2512.05055`), proved under standard
Lean axioms on real Banach spaces.

## Main declarations

- `HasPositiveManifoldInf`, `HasRayZeroEqOne`, `HasRayZeroGeOne`, `HasRayZeroLeOne`,
  `IsCompressiveOnManifold`, `IsExpansiveOnManifold`, `HasNehariFixedPointConditions`: radial ray
  and boundary norm hypotheses on the Nehari-type manifold $U_b$.
- `nehari_fixedPt_in_manifold`, `nehari_fixedPt_in_manifold_of_pointed`,
  `nehari_fixedPt_in_manifold_univ`, `nehari_fixedPt_in_manifold_coe`: existence and ray-energy
  maximization of fixed points in $U_b \subseteq K_{rR}$.
- `not_nehari_fixedPt_real_univ`: finite-dimensional sharpness counterexample on
  $X = K = \mathbb{R}$ when $T(u) = -u$.
- `nehari_fixedPt_in_closure`, `nehari_fixedPt_ne_zero_of_map_zero_ne_zero`: Leray–Schauder
  existence of fixed points in $\overline{U}$.
- `HasUniqueRadialMin`, `radialMinPoint`, `nehariMinSublevelSet`, `nehariMinManifold`,
  `nehari_min_fixedPt_in_manifold`, `nehari_min_fixedPt_in_manifold_of_pointed`,
  `nehari_min_fixedPt_in_closure`: dual radial-minimum Nehari theory via $-\mathcal{F}$.
- `nehari_multiplicity_fin`, `nehari_multiplicity_nat_increasing`,
  `nehari_multiplicity_nat_decreasing`: finite and countably infinite multiplicity in disjoint
  conical annuli.

## Source correspondence (`sn-article.tex`)

- Lines 564–598 (`(h2)`–`(h7)`): `HasPositiveManifoldInf`, `HasRayZeroEqOne`, `HasRayZeroGeOne`,
  `HasRayZeroLeOne`, `IsCompressiveOnManifold`, `IsExpansiveOnManifold`,
  `HasNehariFixedPointConditions`.
- Lines 601–634 (`\label{t1}`): `nehari_fixedPt_in_manifold`,
  `nehari_fixedPt_in_manifold_of_pointed`, `nehari_fixedPt_in_manifold_univ`,
  `nehari_fixedPt_in_manifold_coe`, `not_nehari_fixedPt_real_univ`.
- Lines 637–663 (`\label{teorema alternative neliniara}` and unlabelled remark):
  `nehari_fixedPt_in_closure`, `nehari_fixedPt_ne_zero_of_map_zero_ne_zero`.
- Lines 666–676 (`\label{r3}`, `(h1*)`): `HasUniqueRadialMin`, `radialMinPoint`,
  `nehariMinSublevelSet`, `nehariMinManifold`, `hasUniqueRadialMax_neg_iff`,
  `nehari_min_fixedPt_in_manifold`, `nehari_min_fixedPt_in_manifold_of_pointed`,
  `nehari_min_fixedPt_in_closure`.
- Lines 684–721 (`\label{t1 copy(1)}`): `nehari_multiplicity_fin`,
  `nehari_multiplicity_nat_increasing`, `nehari_multiplicity_nat_decreasing`.

## Formalization notes

Because Section 2.1 (lines 359–362) allows a nondegenerate cone (wedge) to equal the whole space
$K = X$, the proof of `\label{t1}` (lines 611–615) invokes `\label{tkl}` on $U \subseteq K$, which
requires the cone admissibility disjunction $(\exists v \in K,\ -v \notin K)$ or infinite
dimensionality of $\mathrm{span}_{\mathbb{R}}(K)$ established in `KrasnoselskiiLadyzhenskii.lean`.
On $X = K = \mathbb{R}$ with $r = 0$, $R = \infty$, $T(u) = -u$, and
$\mathcal{F}(x, y, w) = (yw - xw)\max(xw, 0) + (1 - yw)\max(-xw, 0)$, all standing hypotheses and
conditions `(h1)`–`(h7)` hold ($t_v = 1$ on $K_1 = \{-1, 1\}$ with radial energy
$t^2/2 - t^3/3$), whereas $T$ has no nonzero fixed point (`not_nehari_fixedPt_real_univ`). By
contrast, `\label{teorema alternative neliniara}` (`nehari_fixedPt_in_closure`) uses only the
Leray–Schauder nonlinear alternative and holds without any cone admissibility restriction.
-/

public section

namespace Papers.arxiv_2512_05055

open Filter MeasureTheory Set Topology

/-! ### 1. Boundary Infimum, Ray-Zero, and Compression/Expansion Hypotheses -/

section Hypotheses
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Positive infimum $\inf_{u \in U_b} \|T(u)\| > 0$ on the Nehari-type manifold. -/
def HasPositiveManifoldInf (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ)
    (R : EReal) : Prop := 0 < sInf ((fun u ↦ ‖T u‖) '' nehariManifold K F T r R)

lemma hasPositiveManifoldInf_def (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) :
    HasPositiveManifoldInf K F T r R =
      (0 < sInf ((fun u ↦ ‖T u‖) '' nehariManifold K F T r R)) := by rfl

@[simp, grind =] lemma hasPositiveManifoldInf_iff {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    {r : ℝ} {R : EReal} : HasPositiveManifoldInf K F T r R ↔
      0 < sInf ((fun u ↦ ‖T u‖) '' nehariManifold K F T r R) := by rfl

/-- On a nondegenerate cone $K$, `HasPositiveManifoldInf` is equivalent to a uniform positive lower
bound $c \le \|T(u)\|$ across $u \in U_b$. -/
lemma hasPositiveManifoldInf_iff_exists_pos_le {K : Set X} (hK : IsNondegenerateCone K)
    {F : X → X → X → ℝ} {T : X → X} {r : ℝ} {R : EReal} : HasPositiveManifoldInf K F T r R ↔
      ∃ c > (0 : ℝ), ∀ u ∈ nehariManifold K F T r R, c ≤ ‖T u‖ := by
  rw [hasPositiveManifoldInf_iff]
  have hbdd : BddBelow ((fun u ↦ ‖T u‖) '' nehariManifold K F T r R) :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact norm_nonneg _⟩
  exact ⟨fun hpos ↦ ⟨_, hpos, fun u hu ↦ csInf_le hbdd (mem_image_of_mem _ hu)⟩,
    fun ⟨c, hc, hle⟩ ↦ lt_of_lt_of_le hc (le_csInf ((nehariManifold_nonempty hK F T r R).image _)
      (by rintro _ ⟨u, hu, rfl⟩; exact hle u hu))⟩

/-- Exact ray-zero condition: $\mathcal{F}(tu, u, u / \|u\|) = 0$ for $u \in K \setminus \{0\}$ and
$t > 0$ implies $t = 1$. -/
def HasRayZeroEqOne (K : Set X) (F : X → X → X → ℝ) : Prop :=
  ∀ u ∈ K, u ≠ 0 → ∀ t > (0 : ℝ), F (t • u) u (‖u‖⁻¹ • u) = 0 → t = 1

lemma hasRayZeroEqOne_def (K : Set X) (F : X → X → X → ℝ) : HasRayZeroEqOne K F =
    (∀ u ∈ K, u ≠ 0 → ∀ t > (0 : ℝ), F (t • u) u (‖u‖⁻¹ • u) = 0 → t = 1) := by rfl

@[simp, grind =] lemma hasRayZeroEqOne_iff {K : Set X} {F : X → X → X → ℝ} : HasRayZeroEqOne K F ↔
    ∀ u ∈ K, u ≠ 0 → ∀ t > (0 : ℝ), F (t • u) u (‖u‖⁻¹ • u) = 0 → t = 1 := by rfl

/-- Super-unit ray-zero condition: $\mathcal{F}(tu, u, u / \|u\|) = 0$ for $u \in K \setminus \{0\}$
and $t > 0$ implies $1 \le t$. -/
def HasRayZeroGeOne (K : Set X) (F : X → X → X → ℝ) : Prop :=
  ∀ u ∈ K, u ≠ 0 → ∀ t > (0 : ℝ), F (t • u) u (‖u‖⁻¹ • u) = 0 → 1 ≤ t

lemma hasRayZeroGeOne_def (K : Set X) (F : X → X → X → ℝ) : HasRayZeroGeOne K F =
    (∀ u ∈ K, u ≠ 0 → ∀ t > (0 : ℝ), F (t • u) u (‖u‖⁻¹ • u) = 0 → 1 ≤ t) := by rfl

@[simp, grind =] lemma hasRayZeroGeOne_iff {K : Set X} {F : X → X → X → ℝ} : HasRayZeroGeOne K F ↔
    ∀ u ∈ K, u ≠ 0 → ∀ t > (0 : ℝ), F (t • u) u (‖u‖⁻¹ • u) = 0 → 1 ≤ t := by rfl

/-- Sub-unit ray-zero condition: $\mathcal{F}(tu, u, u / \|u\|) = 0$ for $u \in K \setminus \{0\}$
and $t > 0$ implies $t \le 1$. -/
def HasRayZeroLeOne (K : Set X) (F : X → X → X → ℝ) : Prop :=
  ∀ u ∈ K, u ≠ 0 → ∀ t > (0 : ℝ), F (t • u) u (‖u‖⁻¹ • u) = 0 → t ≤ 1

lemma hasRayZeroLeOne_def (K : Set X) (F : X → X → X → ℝ) : HasRayZeroLeOne K F =
    (∀ u ∈ K, u ≠ 0 → ∀ t > (0 : ℝ), F (t • u) u (‖u‖⁻¹ • u) = 0 → t ≤ 1) := by rfl

@[simp, grind =] lemma hasRayZeroLeOne_iff {K : Set X} {F : X → X → X → ℝ} : HasRayZeroLeOne K F ↔
    ∀ u ∈ K, u ≠ 0 → ∀ t > (0 : ℝ), F (t • u) u (‖u‖⁻¹ • u) = 0 → t ≤ 1 := by rfl

/-- Norm compression $\|T(u)\| \le \|u\|$ for all $u \in U_b$. -/
def IsCompressiveOnManifold (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ)
    (R : EReal) : Prop := ∀ u ∈ nehariManifold K F T r R, ‖T u‖ ≤ ‖u‖

lemma isCompressiveOnManifold_def (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) :
    IsCompressiveOnManifold K F T r R = (∀ u ∈ nehariManifold K F T r R, ‖T u‖ ≤ ‖u‖) := by rfl

@[simp, grind =] lemma isCompressiveOnManifold_iff {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    {r : ℝ} {R : EReal} :
    IsCompressiveOnManifold K F T r R ↔ ∀ u ∈ nehariManifold K F T r R, ‖T u‖ ≤ ‖u‖ := by rfl

/-- Norm expansion $\|u\| \le \|T(u)\|$ for all $u \in U_b$. -/
def IsExpansiveOnManifold (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) : Prop :=
  ∀ u ∈ nehariManifold K F T r R, ‖u‖ ≤ ‖T u‖

lemma isExpansiveOnManifold_def (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) :
    IsExpansiveOnManifold K F T r R = (∀ u ∈ nehariManifold K F T r R, ‖u‖ ≤ ‖T u‖) := by rfl

@[simp, grind =] lemma isExpansiveOnManifold_iff {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    {r : ℝ} {R : EReal} :
    IsExpansiveOnManifold K F T r R ↔ ∀ u ∈ nehariManifold K F T r R, ‖u‖ ≤ ‖T u‖ := by rfl

/-- Disjunction of the three fixed-point hypothesis triples on the Nehari-type manifold $U_b$. -/
def HasNehariFixedPointConditions (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ)
    (R : EReal) : Prop :=
  (HasPositiveManifoldInf K F T r R ∧ HasRayZeroEqOne K F) ∨
    (HasPositiveManifoldInf K F T r R ∧ HasRayZeroGeOne K F ∧ IsCompressiveOnManifold K F T r R) ∨
    (HasPositiveManifoldInf K F T r R ∧ HasRayZeroLeOne K F ∧ IsExpansiveOnManifold K F T r R)

lemma hasNehariFixedPointConditions_def (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ)
    (R : EReal) : HasNehariFixedPointConditions K F T r R =
      ((HasPositiveManifoldInf K F T r R ∧ HasRayZeroEqOne K F) ∨
        (HasPositiveManifoldInf K F T r R ∧ HasRayZeroGeOne K F ∧
          IsCompressiveOnManifold K F T r R) ∨
        (HasPositiveManifoldInf K F T r R ∧ HasRayZeroLeOne K F ∧
          IsExpansiveOnManifold K F T r R)) := by rfl

@[simp, grind =] lemma hasNehariFixedPointConditions_iff {K : Set X} {F : X → X → X → ℝ}
    {T : X → X} {r : ℝ} {R : EReal} : HasNehariFixedPointConditions K F T r R ↔
      (HasPositiveManifoldInf K F T r R ∧ HasRayZeroEqOne K F) ∨
        (HasPositiveManifoldInf K F T r R ∧ HasRayZeroGeOne K F ∧
          IsCompressiveOnManifold K F T r R) ∨
        (HasPositiveManifoldInf K F T r R ∧ HasRayZeroLeOne K F ∧
          IsExpansiveOnManifold K F T r R) := by rfl

end Hypotheses

/-! ### 2. Nehari Fixed-Point Theorem on the Manifold and Sharpness Counterexample -/

section MainFixedPoint
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Nehari fixed-point and localization theorem**: for a completely continuous cone self-map
$T : K \to K$ and a continuous radial potential $\mathcal{F}$ satisfying `HasUniqueRadialMax` and
`HasNehariFixedPointConditions` on an admissible nondegenerate cone $K$, $T$ admits a fixed point
$u \in U_b$ maximizing the radial energy along its normalized direction $u / \|u\|$. -/
theorem nehari_fixedPt_in_manifold {K : Set X} {F : X → X → X → ℝ} {T : X → X} {r : ℝ}
    {R : EReal} (hK : IsNondegenerateCone K)
    (hK_adm : (∃ v ∈ K, -v ∉ K) ∨ ¬ FiniteDimensional ℝ (Submodule.span ℝ K))
    (hTK : MapsTo T K K) (hT : IsCompletelyContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1)))
    (h1 : HasUniqueRadialMax K F T r R)
    (hcond : HasNehariFixedPointConditions K F T r R) :
    ∃ u ∈ nehariManifold K F T r R, T u = u ∧
      IsMaxOn (radialEnergy F T (‖u‖⁻¹ • u)) (annularInterval r R) ‖u‖ ∧
      IsMaxOn (radialEnergy F T (‖u‖⁻¹ • u)) (openAnnularInterval r R) ‖u‖ := by
  have h2 : HasPositiveManifoldInf K F T r R := by
    rcases hcond with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  let U : Set X := nehariSublevelSet K F T r R
  have hUK : U ⊆ K := nehariSublevelSet_subset_cone hK
  have hclU_K : closure U ⊆ K := hK.isClosed.closure_subset_iff.mpr hUK
  have hdiff : closure U \ U = nehariManifold K F T r R :=
    closure_diff_nehariSublevelSet_eq hK hTK hT.continuousOn hF_cont h1
  have hinf : 0 < sInf ((fun x ↦ ‖T x‖) '' (closure U \ U)) := by
    rwa [hdiff, ← hasPositiveManifoldInf_iff]
  obtain ⟨lam₀, hlam₀, u, hu_diff, hu_eig⟩ := krasnoselskii_ladyzhenskii_subspace hK hK_adm hUK
    (isOpen_preimage_nehariSublevelSet hK hTK hT.continuousOn hF_cont h1)
    (isBounded_nehariSublevelSet h1) (zero_mem_nehariSublevelSet hK h1)
    (hTK.mono_left hclU_K) (hT.mono hclU_K) hinf
  have hu_mem : u ∈ nehariManifold K F T r R := hdiff ▸ hu_diff
  obtain ⟨huK, hu0, _⟩ := (mem_nehariManifold_iff_norm hK h1).mp hu_mem
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let t : ℝ := lam₀⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hlam₀
  have hTu : T u = t • u :=
    (inv_smul_smul₀ hlam₀.ne' (T u)).symm.trans (congrArg (t • ·) hu_eig.symm)
  have hpot : F (t • u) u (‖u‖⁻¹ • u) = 0 :=
    hTu ▸ potential_eq_zero_of_mem_nehariManifold hK hTK hT.continuousOn hF_cont h1 hu_mem
  have ht_one : t = 1 := by
    rcases hcond with ⟨_, h3⟩ | ⟨_, h4, h6⟩ | ⟨_, h5, h7⟩
    · exact h3 u huK hu0 t ht_pos hpot
    · have hge : 1 ≤ t := h4 u huK hu0 t ht_pos hpot
      have hle_norm : t * ‖u‖ ≤ ‖u‖ := by
        simpa [hTu, norm_smul, Real.norm_of_nonneg ht_pos.le] using h6 u hu_mem
      exact le_antisymm ((mul_le_iff_le_one_left hu_pos).mp hle_norm) hge
    · have hle : t ≤ 1 := h5 u huK hu0 t ht_pos hpot
      have hge_norm : ‖u‖ ≤ t * ‖u‖ := by
        simpa [hTu, norm_smul, Real.norm_of_nonneg ht_pos.le] using h7 u hu_mem
      exact le_antisymm hle ((le_mul_iff_one_le_left hu_pos).mp hge_norm)
  refine ⟨u, hu_mem, by rw [hTu, ht_one, one_smul],
    isMaxOn_radialEnergy_of_mem_nehariManifold hK h1 hu_mem,
    isMaxOn_openAnnularInterval_of_mem_nehariManifold hK h1 hu_mem⟩

/-- Pointed-cone specialization of `nehari_fixedPt_in_manifold` valid in every dimension when
$K \cap (-K) = \{0\}$. -/
theorem nehari_fixedPt_in_manifold_of_pointed {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    {r : ℝ} {R : EReal} (hK : IsNondegenerateCone K) (hpointed : ∀ x ∈ K, -x ∈ K → x = 0)
    (hTK : MapsTo T K K) (hT : IsCompletelyContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1)))
    (h1 : HasUniqueRadialMax K F T r R)
    (hcond : HasNehariFixedPointConditions K F T r R) :
    ∃ u ∈ nehariManifold K F T r R, T u = u ∧
      IsMaxOn (radialEnergy F T (‖u‖⁻¹ • u)) (annularInterval r R) ‖u‖ ∧
      IsMaxOn (radialEnergy F T (‖u‖⁻¹ • u)) (openAnnularInterval r R) ‖u‖ := by
  obtain ⟨v, hvK, hv0⟩ := hK.diff_zero_nonempty
  exact nehari_fixedPt_in_manifold hK (Or.inl ⟨v, hvK, fun hnv ↦ hv0 (hpointed v hvK hnv)⟩)
    hTK hT hF_cont h1 hcond

/-- Infinite-dimensional whole-space specialization ($K = X$) of `nehari_fixedPt_in_manifold`. -/
theorem nehari_fixedPt_in_manifold_univ (hX_inf : ¬ FiniteDimensional ℝ X) {F : X → X → X → ℝ}
    {T : X → X} {r : ℝ} {R : EReal} (hT : IsCompletelyContinuousOn T Set.univ)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ (Set.univ ×ˢ coneSphere Set.univ 1)))
    (h1 : HasUniqueRadialMax Set.univ F T r R)
    (hcond : HasNehariFixedPointConditions Set.univ F T r R) :
    ∃ u ∈ nehariManifold Set.univ F T r R, T u = u ∧
      IsMaxOn (radialEnergy F T (‖u‖⁻¹ • u)) (annularInterval r R) ‖u‖ ∧
      IsMaxOn (radialEnergy F T (‖u‖⁻¹ • u)) (openAnnularInterval r R) ‖u‖ := by
  have : Nontrivial X := by by_contra! hsub; exact hX_inf inferInstance
  have hspan_inf : ¬ FiniteDimensional ℝ (Submodule.span ℝ (Set.univ : Set X)) := by
    rw [Submodule.span_univ]
    exact fun _ ↦ hX_inf (Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl))
  exact nehari_fixedPt_in_manifold isNondegenerateCone_univ (Or.inr hspan_inf)
    (mapsTo_univ _ _) hT hF_cont h1 hcond

/-- Finite-annulus specialization ($0 \le r < R < \infty$) of `nehari_fixedPt_in_manifold`,
yielding $u \in K$ with $r < \|u\| < R$ and maximization on $[r, R]$ and $(r, R)$. -/
theorem nehari_fixedPt_in_manifold_coe {K : Set X} {F : X → X → X → ℝ} {T : X → X} {r R : ℝ}
    (hK : IsNondegenerateCone K)
    (hK_adm : (∃ v ∈ K, -v ∉ K) ∨ ¬ FiniteDimensional ℝ (Submodule.span ℝ K))
    (hTK : MapsTo T K K) (hT : IsCompletelyContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1)))
    (h1 : HasUniqueRadialMax K F T r (R : EReal))
    (hcond : HasNehariFixedPointConditions K F T r (R : EReal)) :
    ∃ u ∈ nehariManifold K F T r (R : EReal), u ∈ K ∧ r < ‖u‖ ∧ ‖u‖ < R ∧ T u = u ∧
      IsMaxOn (radialEnergy F T (‖u‖⁻¹ • u)) (Set.Icc r R) ‖u‖ ∧
      IsMaxOn (radialEnergy F T (‖u‖⁻¹ • u)) (Set.Ioo r R) ‖u‖ := by
  obtain ⟨u, hu, hfix, hmax_cl, hmax_op⟩ :=
    nehari_fixedPt_in_manifold hK hK_adm hTK hT hF_cont h1 hcond
  have huK : u ∈ K := ((mem_nehariManifold_iff_norm hK h1).mp hu).1
  have hIoo : ‖u‖ ∈ Set.Ioo r R := by
    simpa using norm_mem_openAnnularInterval_of_mem_nehariManifold h1 hu
  rw [annularInterval_coe] at hmax_cl
  rw [openAnnularInterval_coe] at hmax_op
  exact ⟨u, hu, huK, hIoo.1, hIoo.2, hfix, hmax_cl, hmax_op⟩

end MainFixedPoint

/-- **Finite-dimensional counterexample when $K = X$**: on $X = K = \mathbb{R}$ with $r = 0$,
$R = \infty$, $T(u) = -u$, and
$\mathcal{F}(x, y, w) = (yw - xw)\max(xw, 0) + (1 - yw)\max(-xw, 0)$, all standing hypotheses and
conditions `(h1)`–`(h7)` hold, yet $T$ has no fixed point in `nehariManifold`. -/
theorem not_nehari_fixedPt_real_univ :
    let T : ℝ → ℝ := fun u ↦ -u
    let F : ℝ → ℝ → ℝ → ℝ := fun x y w ↦
      (y * w - x * w) * max (x * w) 0 + (1 - y * w) * max (-(x * w)) 0
    IsNondegenerateCone (Set.univ : Set ℝ) ∧
      MapsTo T Set.univ Set.univ ∧
      IsCompletelyContinuousOn T Set.univ ∧
      Continuous (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) ∧
      HasUniqueRadialMax (Set.univ : Set ℝ) F T 0 ⊤ ∧
      HasPositiveManifoldInf (Set.univ : Set ℝ) F T 0 ⊤ ∧
      HasRayZeroEqOne (Set.univ : Set ℝ) F ∧
      HasRayZeroGeOne (Set.univ : Set ℝ) F ∧
      HasRayZeroLeOne (Set.univ : Set ℝ) F ∧
      IsCompressiveOnManifold (Set.univ : Set ℝ) F T 0 ⊤ ∧
      IsExpansiveOnManifold (Set.univ : Set ℝ) F T 0 ⊤ ∧
      ¬ ∃ u ∈ nehariManifold (Set.univ : Set ℝ) F T 0 ⊤, T u = u := by
  intro T F
  have hcc : IsCompletelyContinuousOn T Set.univ :=
    ⟨continuous_neg.continuousOn, fun B _ hB ↦ Metric.isCompact_of_isClosed_isBounded
      isClosed_closure (LipschitzWith.id.neg.isBounded_image hB).closure⟩
  have hF_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) := by
    dsimp [F]; fun_prop
  have hE_eq : ∀ v ∈ coneSphere (Set.univ : Set ℝ) 1, ∀ t : ℝ, 0 ≤ t →
      radialEnergy F T v t = t ^ 2 / 2 - t ^ 3 / 3 := fun v hv t ht ↦ by
    have hvv : v * v = 1 := by
      have habs : |v| = 1 := by simpa [Real.norm_eq_abs] using (mem_coneSphere_iff.mp hv).2
      nlinarith [sq_abs v]
    rw [radialEnergy_def]
    have hcongr : ∫ s in (0 : ℝ)..t, F (T (s • v)) (s • v) v = ∫ s in (0 : ℝ)..t, (s - s ^ 2) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht] at hs
      have hxv : T (s • v) * v = -s := by simp [T, mul_assoc, hvv]
      have hyv : (s • v) * v = s := by simp [mul_assoc, hvv]
      change ((s • v) * v - T (s • v) * v) * max (T (s • v) * v) 0 +
          (1 - (s • v) * v) * max (-(T (s • v) * v)) 0 = s - s ^ 2
      rw [hxv, hyv, max_eq_right (by linarith [hs.1] : -s ≤ 0), neg_neg, max_eq_left hs.1]
      ring
    rw [hcongr]
    have hprim : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 - (1 / 3 : ℝ) * x ^ 3) (s - s ^ 2) s :=
      fun s _ ↦ by
        convert ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).sub
          ((hasDerivAt_pow 3 s).const_mul (1 / 3 : ℝ)) using 1
        ring
    have hint : IntervalIntegrable (fun s : ℝ ↦ s - s ^ 2) volume 0 t :=
      (continuous_id.sub (continuous_pow 2)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
    ring
  have h1 : HasUniqueRadialMax (Set.univ : Set ℝ) F T 0 ⊤ := by
    rw [hasUniqueRadialMax_iff]
    refine ⟨le_rfl, 1 / 2, 2, by norm_num, by norm_num, by norm_num, le_top, fun v hv ↦ ?_⟩
    refine ⟨1, by norm_num, ?_, ?_⟩
    · intro t ht
      have ht0 : 0 ≤ t := by simpa using ht
      change radialEnergy F T v t ≤ radialEnergy F T v 1
      rw [hE_eq v hv t ht0, hE_eq v hv 1 zero_le_one]
      nlinarith [sq_nonneg (t - 1)]
    · intro t ht ht_max
      have ht0 : 0 ≤ t := by simpa using ht
      have hge : (1 : ℝ) ^ 2 / 2 - 1 ^ 3 / 3 ≤ t ^ 2 / 2 - t ^ 3 / 3 := by
        rw [← hE_eq v hv 1 zero_le_one, ← hE_eq v hv t ht0]
        exact ht_max (by simp)
      have hprod : (t - 1) ^ 2 * (2 * t + 1) ≤ 0 := by nlinarith
      have hsq : (t - 1) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hprod (by linarith)
      nlinarith [sq_nonneg (t - 1)]
  have h2 : HasPositiveManifoldInf (Set.univ : Set ℝ) F T 0 ⊤ := by
    rw [hasPositiveManifoldInf_iff_exists_pos_le isNondegenerateCone_univ]
    refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := mem_nehariManifold_iff.mp hu
    have htv_eq : radialMaxPoint (Set.univ : Set ℝ) F T 0 ⊤ v = 1 := by
      symm
      refine radialMaxPoint_unique h1 hv (by simp) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := by simpa using ht
      change radialEnergy F T v t ≤ radialEnergy F T v 1
      rw [hE_eq v hv t ht0, hE_eq v hv 1 zero_le_one]
      nlinarith [sq_nonneg (t - 1)]
    rw [htv_eq, one_smul]; simp [T, (mem_coneSphere_iff.mp hv).2]
  have h3 : HasRayZeroEqOne (Set.univ : Set ℝ) F := by
    intro u _ hu0 t ht hpot
    have hu_abs : 0 < |u| := abs_pos.mpr hu0
    have huw : u * (‖u‖⁻¹ • u) = |u| := by
      rw [Real.norm_eq_abs, smul_eq_mul]
      calc u * (|u|⁻¹ * u) = |u|⁻¹ * |u| ^ 2 := by rw [sq_abs]; ring
        _ = |u| := by field_simp [hu_abs.ne']
    have htw : (t • u) * (‖u‖⁻¹ • u) = t * |u| := by rw [smul_eq_mul, mul_assoc, huw]
    have ht_pos : 0 < t * |u| := mul_pos ht hu_abs
    change (u * (‖u‖⁻¹ • u) - (t • u) * (‖u‖⁻¹ • u)) * max ((t • u) * (‖u‖⁻¹ • u)) 0 +
        (1 - u * (‖u‖⁻¹ • u)) * max (-((t • u) * (‖u‖⁻¹ • u))) 0 = 0 at hpot
    rw [huw, htw, max_eq_left ht_pos.le, max_eq_right (by linarith : -(t * |u|) ≤ 0),
      mul_zero, add_zero] at hpot
    have hfac : (1 - t) * (t * |u| ^ 2) = 0 := by linear_combination hpot
    rcases mul_eq_zero.mp hfac with h1t | h0
    · linarith
    · exfalso; exact (mul_pos ht (sq_pos_of_pos hu_abs)).ne' h0
  refine ⟨isNondegenerateCone_univ, mapsTo_univ _ _, hcc, hF_cont, h1, h2, h3,
    fun u huK hu0 t ht hp ↦ (h3 u huK hu0 t ht hp).ge,
    fun u huK hu0 t ht hp ↦ (h3 u huK hu0 t ht hp).le,
    fun u _ ↦ by simp [T], fun u _ ↦ by simp [T], ?_⟩
  rintro ⟨u, hu, hfix⟩
  have hu0 : u = 0 := by dsimp [T] at hfix; linarith
  exact ((mem_nehariManifold_iff_norm isNondegenerateCone_univ h1).mp hu).2.1 hu0

/-! ### 3. Leray–Schauder Theorem in the Closure of the Sublevel Set -/

section ClosureFixedPoint
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Nehari existence theorem via the nonlinear alternative**: under `IsNondegenerateCone`,
complete continuity of $T : K \to K$, `HasUniqueRadialMax`, and `HasRayZeroLeOne` (with no cone
admissibility restriction), $T$ admits a fixed point in $\overline{U}$. -/
theorem nehari_fixedPt_in_closure {K : Set X} {F : X → X → X → ℝ} {T : X → X} {r : ℝ} {R : EReal}
    (hK : IsNondegenerateCone K) (hTK : MapsTo T K K) (hT : IsCompletelyContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1)))
    (h1 : HasUniqueRadialMax K F T r R) (h5 : HasRayZeroLeOne K F) :
    ∃ u ∈ closure (nehariSublevelSet K F T r R), T u = u := by
  let U : Set X := nehariSublevelSet K F T r R
  have hUK : U ⊆ K := nehariSublevelSet_subset_cone hK
  have hclU_K : closure U ⊆ K := hK.isClosed.closure_subset_iff.mpr hUK
  rcases nonlinear_alternative_closed hK.isClosed hK.convex hUK
      (isOpen_preimage_nehariSublevelSet hK hTK hT.continuousOn hF_cont h1)
      (isBounded_nehariSublevelSet h1) (zero_mem_nehariSublevelSet hK h1)
      (hTK.mono_left hclU_K) (hT.mono hclU_K) with
    ⟨u, hu, hfix⟩ | ⟨u, hu_diff, lam, hlam, hu_eig⟩
  · exact ⟨u, hu, hfix⟩
  · exfalso
    have hu_mem : u ∈ nehariManifold K F T r R :=
      closure_diff_nehariSublevelSet_eq hK hTK hT.continuousOn hF_cont h1 ▸ hu_diff
    obtain ⟨huK, hu0, _⟩ := (mem_nehariManifold_iff_norm hK h1).mp hu_mem
    have hTu : T u = lam⁻¹ • u :=
      (inv_smul_smul₀ hlam.1.ne' (T u)).symm.trans (congrArg (lam⁻¹ • ·) hu_eig.symm)
    have hpot : F (lam⁻¹ • u) u (‖u‖⁻¹ • u) = 0 := by
      rw [← hTu]
      exact potential_eq_zero_of_mem_nehariManifold hK hTK hT.continuousOn hF_cont h1 hu_mem
    have hle : lam⁻¹ ≤ 1 := h5 u huK hu0 lam⁻¹ (inv_pos.mpr hlam.1) hpot
    have hgt : 1 < lam⁻¹ := (one_lt_inv₀ hlam.1).mpr hlam.2
    linarith

/-- Nontriviality of the fixed point in $\overline{U}$ whenever $T(0) \neq 0$. -/
theorem nehari_fixedPt_ne_zero_of_map_zero_ne_zero {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    {r : ℝ} {R : EReal} (hK : IsNondegenerateCone K) (hTK : MapsTo T K K)
    (hT : IsCompletelyContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1)))
    (h1 : HasUniqueRadialMax K F T r R) (h5 : HasRayZeroLeOne K F) (hT0 : T 0 ≠ 0) :
    ∃ u ∈ closure (nehariSublevelSet K F T r R), u ≠ 0 ∧ T u = u := by
  obtain ⟨u, hu, hfix⟩ := nehari_fixedPt_in_closure hK hTK hT hF_cont h1 h5
  exact ⟨u, hu, fun hu0 ↦ hT0 (hu0 ▸ hfix), hfix⟩

end ClosureFixedPoint

/-! ### 4. Dual Radial-Minimum Formulation via Sign Reversal -/

section RadialMinimum
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform interior unique-radial-minimum hypothesis on `[r, R]`: $0 \le r$ and there exist
$0 < r_0 < R_0 < \infty$ with $r \le r_0$ and $R_0 \le R$ such that for every $v \in K_1$,
$\mathcal{E}(v)$ attains a unique minimum $t_v \in (r_0, R_0)$ on $[r, R]$. -/
def HasUniqueRadialMin (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) : Prop :=
  0 ≤ r ∧ ∃ r₀ R₀ : ℝ, 0 < r₀ ∧ r ≤ r₀ ∧ r₀ < R₀ ∧ (R₀ : EReal) ≤ R ∧
    ∀ v ∈ coneSphere K 1, ∃ t_v ∈ Set.Ioo r₀ R₀,
      IsMinOn (radialEnergy F T v) (annularInterval r R) t_v ∧
      ∀ t ∈ annularInterval r R, IsMinOn (radialEnergy F T v) (annularInterval r R) t → t = t_v

lemma hasUniqueRadialMin_def (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) :
    HasUniqueRadialMin K F T r R = (0 ≤ r ∧ ∃ r₀ R₀ : ℝ, 0 < r₀ ∧ r ≤ r₀ ∧ r₀ < R₀ ∧
      (R₀ : EReal) ≤ R ∧ ∀ v ∈ coneSphere K 1, ∃ t_v ∈ Set.Ioo r₀ R₀,
        IsMinOn (radialEnergy F T v) (annularInterval r R) t_v ∧ ∀ t ∈ annularInterval r R,
          IsMinOn (radialEnergy F T v) (annularInterval r R) t → t = t_v) := by rfl

@[simp, grind =] lemma hasUniqueRadialMin_iff {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    {r : ℝ} {R : EReal} : HasUniqueRadialMin K F T r R ↔ 0 ≤ r ∧ ∃ r₀ R₀ : ℝ, 0 < r₀ ∧ r ≤ r₀ ∧
      r₀ < R₀ ∧ (R₀ : EReal) ≤ R ∧ ∀ v ∈ coneSphere K 1, ∃ t_v ∈ Set.Ioo r₀ R₀,
        IsMinOn (radialEnergy F T v) (annularInterval r R) t_v ∧ ∀ t ∈ annularInterval r R,
          IsMinOn (radialEnergy F T v) (annularInterval r R) t → t = t_v := by rfl

/-- The unique minimizer $t_v$ of `radialEnergy F T v` on `annularInterval r R` when such a unique
minimizer exists, and $0$ otherwise. -/
noncomputable def radialMinPoint (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal)
    (v : X) : ℝ := by
  let _ := K; classical
  exact if h : ∃ t_v ∈ annularInterval r R, IsMinOn (radialEnergy F T v) (annularInterval r R) t_v ∧
      ∀ t ∈ annularInterval r R, IsMinOn (radialEnergy F T v) (annularInterval r R) t → t = t_v
    then Classical.choose h else 0

/-- Dual Nehari sublevel set $\{t v : v \in K_1,\ 0 \le t < t_v\}$ associated with
`radialMinPoint`. -/
def nehariMinSublevelSet (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) : Set X :=
  {u | ∃ v ∈ coneSphere K 1, ∃ t : ℝ, 0 ≤ t ∧ t < radialMinPoint K F T r R v ∧ u = t • v}

lemma nehariMinSublevelSet_def (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) :
    nehariMinSublevelSet K F T r R =
      {u | ∃ v ∈ coneSphere K 1, ∃ t : ℝ, 0 ≤ t ∧ t < radialMinPoint K F T r R v ∧ u = t • v} := by
  rfl

@[simp, grind =] lemma mem_nehariMinSublevelSet_iff {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    {r : ℝ} {R : EReal} {u : X} : u ∈ nehariMinSublevelSet K F T r R ↔
      ∃ v ∈ coneSphere K 1, ∃ t : ℝ, 0 ≤ t ∧ t < radialMinPoint K F T r R v ∧ u = t • v := by rfl

/-- Dual Nehari-type manifold $\{t_v v : v \in K_1\}$ associated with `radialMinPoint`. -/
def nehariMinManifold (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) : Set X :=
  {u | ∃ v ∈ coneSphere K 1, u = radialMinPoint K F T r R v • v}

lemma nehariMinManifold_def (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) :
    nehariMinManifold K F T r R =
      {u | ∃ v ∈ coneSphere K 1, u = radialMinPoint K F T r R v • v} := by rfl

@[simp, grind =] lemma mem_nehariMinManifold_iff {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    {r : ℝ} {R : EReal} {u : X} :
    u ∈ nehariMinManifold K F T r R ↔
      ∃ v ∈ coneSphere K 1, u = radialMinPoint K F T r R v • v := by rfl

/-- Fixed-point hypothesis disjunction on `nehariMinManifold`. -/
def HasNehariMinFixedPointConditions (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ)
    (R : EReal) : Prop :=
  (0 < sInf ((fun u ↦ ‖T u‖) '' nehariMinManifold K F T r R) ∧ HasRayZeroEqOne K F) ∨
    (0 < sInf ((fun u ↦ ‖T u‖) '' nehariMinManifold K F T r R) ∧ HasRayZeroGeOne K F ∧
      ∀ u ∈ nehariMinManifold K F T r R, ‖T u‖ ≤ ‖u‖) ∨
    (0 < sInf ((fun u ↦ ‖T u‖) '' nehariMinManifold K F T r R) ∧ HasRayZeroLeOne K F ∧
      ∀ u ∈ nehariMinManifold K F T r R, ‖u‖ ≤ ‖T u‖)

lemma hasNehariMinFixedPointConditions_def (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ)
    (R : EReal) : HasNehariMinFixedPointConditions K F T r R =
      ((0 < sInf ((fun u ↦ ‖T u‖) '' nehariMinManifold K F T r R) ∧ HasRayZeroEqOne K F) ∨
        (0 < sInf ((fun u ↦ ‖T u‖) '' nehariMinManifold K F T r R) ∧ HasRayZeroGeOne K F ∧
          ∀ u ∈ nehariMinManifold K F T r R, ‖T u‖ ≤ ‖u‖) ∨
        (0 < sInf ((fun u ↦ ‖T u‖) '' nehariMinManifold K F T r R) ∧ HasRayZeroLeOne K F ∧
          ∀ u ∈ nehariMinManifold K F T r R, ‖u‖ ≤ ‖T u‖)) := by rfl

@[simp, grind =] lemma hasNehariMinFixedPointConditions_iff {K : Set X} {F : X → X → X → ℝ}
    {T : X → X} {r : ℝ} {R : EReal} : HasNehariMinFixedPointConditions K F T r R ↔
      (0 < sInf ((fun u ↦ ‖T u‖) '' nehariMinManifold K F T r R) ∧ HasRayZeroEqOne K F) ∨
        (0 < sInf ((fun u ↦ ‖T u‖) '' nehariMinManifold K F T r R) ∧ HasRayZeroGeOne K F ∧
          ∀ u ∈ nehariMinManifold K F T r R, ‖T u‖ ≤ ‖u‖) ∨
        (0 < sInf ((fun u ↦ ‖T u‖) '' nehariMinManifold K F T r R) ∧ HasRayZeroLeOne K F ∧
          ∀ u ∈ nehariMinManifold K F T r R, ‖u‖ ≤ ‖T u‖) := by rfl

/-- Negating the potential negates the radial energy functional. -/
@[simp] lemma radialEnergy_neg (F : X → X → X → ℝ) (T : X → X) (v : X) (t : ℝ) :
    radialEnergy (-F) T v t = -radialEnergy F T v t := by
  simp [radialEnergy_def, intervalIntegral.integral_neg]

/-- Maximizing `radialEnergy (-F) T v` is equivalent to minimizing `radialEnergy F T v`. -/
lemma isMaxOn_radialEnergy_neg_iff {F : X → X → X → ℝ} {T : X → X} {v : X} {s : Set ℝ} {t : ℝ} :
    IsMaxOn (radialEnergy (-F) T v) s t ↔ IsMinOn (radialEnergy F T v) s t := by
  simp [IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter]

/-- Equivalence between `HasUniqueRadialMax` for $-\mathcal{F}$ and `HasUniqueRadialMin` for
$\mathcal{F}$. -/
theorem hasUniqueRadialMax_neg_iff {K : Set X} {F : X → X → X → ℝ} {T : X → X} {r : ℝ}
    {R : EReal} : HasUniqueRadialMax K (-F) T r R ↔ HasUniqueRadialMin K F T r R := by
  simp_rw [hasUniqueRadialMax_iff, hasUniqueRadialMin_iff, isMaxOn_radialEnergy_neg_iff]

/-- Identity `radialMaxPoint K (-F) T r R v = radialMinPoint K F T r R v`. -/
@[simp] theorem radialMaxPoint_neg (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ)
    (R : EReal) (v : X) : radialMaxPoint K (-F) T r R v = radialMinPoint K F T r R v := by
  by_cases hex : ∃ t_v ∈ annularInterval r R,
      IsMinOn (radialEnergy F T v) (annularInterval r R) t_v ∧
      ∀ t ∈ annularInterval r R, IsMinOn (radialEnergy F T v) (annularInterval r R) t → t = t_v
  · have hex_max : ∃ t_v ∈ annularInterval r R,
        IsMaxOn (radialEnergy (-F) T v) (annularInterval r R) t_v ∧
        ∀ t ∈ annularInterval r R,
          IsMaxOn (radialEnergy (-F) T v) (annularInterval r R) t → t = t_v := by
      simpa only [isMaxOn_radialEnergy_neg_iff] using hex
    have hmax_spec := radialMaxPoint_spec_of_exists (K := K) hex_max
    have hmin_eq : radialMinPoint K F T r R v = Classical.choose hex := by
      dsimp only [radialMinPoint]; split_ifs; rfl
    rw [hmin_eq]
    exact (Classical.choose_spec hex).2.2 _ hmax_spec.1
      (isMaxOn_radialEnergy_neg_iff.mp hmax_spec.2.1)
  · have hnot_max : ¬ ∃ t_v ∈ annularInterval r R,
        IsMaxOn (radialEnergy (-F) T v) (annularInterval r R) t_v ∧
        ∀ t ∈ annularInterval r R,
          IsMaxOn (radialEnergy (-F) T v) (annularInterval r R) t → t = t_v := by
      simpa only [isMaxOn_radialEnergy_neg_iff] using hex
    rw [radialMaxPoint_eq_zero_of_not_exists hnot_max]
    dsimp only [radialMinPoint]; split_ifs; rfl

/-- Identity between `nehariSublevelSet` for $-\mathcal{F}$ and `nehariMinSublevelSet` for
$\mathcal{F}$. -/
@[simp] theorem nehariSublevelSet_neg (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ)
    (R : EReal) : nehariSublevelSet K (-F) T r R = nehariMinSublevelSet K F T r R := by
  ext u; simp

/-- Identity between `nehariManifold` for $-\mathcal{F}$ and `nehariMinManifold` for
$\mathcal{F}$. -/
@[simp] theorem nehariManifold_neg (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ)
    (R : EReal) : nehariManifold K (-F) T r R = nehariMinManifold K F T r R := by
  ext u; simp

/-- Invariance of ray-zero and boundary conditions under $\mathcal{F} \mapsto -\mathcal{F}$. -/
lemma hasNehariFixedPointConditions_neg_iff {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    {r : ℝ} {R : EReal} :
    HasNehariFixedPointConditions K (-F) T r R ↔ HasNehariMinFixedPointConditions K F T r R := by
  simp

end RadialMinimum

section RadialMinimumTheorems
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Dual radial-minimum Nehari fixed-point theorem on `nehariMinManifold`. -/
theorem nehari_min_fixedPt_in_manifold {K : Set X} {F : X → X → X → ℝ} {T : X → X} {r : ℝ}
    {R : EReal} (hK : IsNondegenerateCone K)
    (hK_adm : (∃ v ∈ K, -v ∉ K) ∨ ¬ FiniteDimensional ℝ (Submodule.span ℝ K))
    (hTK : MapsTo T K K) (hT : IsCompletelyContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1)))
    (h1 : HasUniqueRadialMin K F T r R)
    (hcond : HasNehariMinFixedPointConditions K F T r R) :
    ∃ u ∈ nehariMinManifold K F T r R, T u = u ∧
      IsMinOn (radialEnergy F T (‖u‖⁻¹ • u)) (annularInterval r R) ‖u‖ ∧
      IsMinOn (radialEnergy F T (‖u‖⁻¹ • u)) (openAnnularInterval r R) ‖u‖ := by
  obtain ⟨u, hu, hfix, hmax_cl, hmax_op⟩ := nehari_fixedPt_in_manifold (F := -F) hK hK_adm hTK hT
    hF_cont.neg (hasUniqueRadialMax_neg_iff.mpr h1)
    (hasNehariFixedPointConditions_neg_iff.mpr hcond)
  exact ⟨u, nehariManifold_neg K F T r R ▸ hu, hfix,
    isMaxOn_radialEnergy_neg_iff.mp hmax_cl, isMaxOn_radialEnergy_neg_iff.mp hmax_op⟩

/-- Pointed-cone specialization of `nehari_min_fixedPt_in_manifold`. -/
theorem nehari_min_fixedPt_in_manifold_of_pointed {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    {r : ℝ} {R : EReal} (hK : IsNondegenerateCone K) (hpointed : ∀ x ∈ K, -x ∈ K → x = 0)
    (hTK : MapsTo T K K) (hT : IsCompletelyContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1)))
    (h1 : HasUniqueRadialMin K F T r R)
    (hcond : HasNehariMinFixedPointConditions K F T r R) :
    ∃ u ∈ nehariMinManifold K F T r R, T u = u ∧
      IsMinOn (radialEnergy F T (‖u‖⁻¹ • u)) (annularInterval r R) ‖u‖ ∧
      IsMinOn (radialEnergy F T (‖u‖⁻¹ • u)) (openAnnularInterval r R) ‖u‖ := by
  obtain ⟨v, hvK, hv0⟩ := hK.diff_zero_nonempty
  exact nehari_min_fixedPt_in_manifold hK
    (Or.inl ⟨v, hvK, fun hnv ↦ hv0 (hpointed v hvK hnv)⟩) hTK hT hF_cont h1 hcond

/-- Dual radial-minimum Leray–Schauder fixed-point theorem in
`closure (nehariMinSublevelSet K F T r R)`. -/
theorem nehari_min_fixedPt_in_closure {K : Set X} {F : X → X → X → ℝ} {T : X → X} {r : ℝ}
    {R : EReal} (hK : IsNondegenerateCone K) (hTK : MapsTo T K K)
    (hT : IsCompletelyContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1)))
    (h1 : HasUniqueRadialMin K F T r R) (h5 : HasRayZeroLeOne K F) :
    ∃ u ∈ closure (nehariMinSublevelSet K F T r R), T u = u := by
  have h5_neg : HasRayZeroLeOne K (-F) := by simpa [HasRayZeroLeOne] using h5
  obtain ⟨u, hu, hfix⟩ := nehari_fixedPt_in_closure (F := -F) hK hTK hT hF_cont.neg
    (hasUniqueRadialMax_neg_iff.mpr h1) h5_neg
  exact ⟨u, nehariSublevelSet_neg K F T r R ▸ hu, hfix⟩

end RadialMinimumTheorems

/-! ### 5. Multiplicity of Fixed Points in Disjoint Conical Annular Regions -/

section Multiplicity
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {K : Set X} {F : X → X → X → ℝ} {T : X → X}

/-- **Finite multiplicity in disjoint conical annuli**: given $n$ ordered intervals $(r_i, R_i)$
with $R_i \le r_j$ for $i < j$ on each of which the Nehari fixed-point hypotheses hold, $T$ admits
$n$ pairwise distinct fixed points $u_i \in K$ with $r_i < \|u_i\| < R_i$. -/
theorem nehari_multiplicity_fin (hK : IsNondegenerateCone K)
    (hK_adm : (∃ v ∈ K, -v ∉ K) ∨ ¬ FiniteDimensional ℝ (Submodule.span ℝ K))
    (hTK : MapsTo T K K) (hT : IsCompletelyContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1)))
    (n : ℕ) (r R : Fin n → ℝ) (hord : ∀ i j, i < j → R i ≤ r j)
    (h1 : ∀ i, HasUniqueRadialMax K F T (r i) (R i : EReal))
    (hcond : ∀ i, HasNehariFixedPointConditions K F T (r i) (R i : EReal)) :
    ∃ u : Fin n → X, Function.Injective u ∧
      ∀ i, u i ∈ K ∧ T (u i) = u i ∧ r i < ‖u i‖ ∧ ‖u i‖ < R i := by
  have hex : ∀ i : Fin n, ∃ w : X, w ∈ K ∧ T w = w ∧ r i < ‖w‖ ∧ ‖w‖ < R i := fun i ↦ by
    obtain ⟨w, _, hwK, hlt₁, hlt₂, hfix, _, _⟩ :=
      nehari_fixedPt_in_manifold_coe hK hK_adm hTK hT hF_cont (h1 i) (hcond i)
    exact ⟨w, hwK, hfix, hlt₁, hlt₂⟩
  choose u hu using hex
  refine ⟨u, fun i j hij ↦ ?_, hu⟩
  have hnorm_eq : ‖u i‖ = ‖u j‖ := congrArg norm hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · linarith [(hu i).2.2.2, hord i j hlt, (hu j).2.2.1]
  · rfl
  · linarith [(hu j).2.2.2, hord j i hgt, (hu i).2.2.1]

/-- **Countably infinite multiplicity with strictly increasing norms**: given intervals
$(r_i, R_i)$ ($i \in \mathbb{N}$) satisfying $R_i \le r_{i+1}$ on each of which the Nehari
fixed-point hypotheses hold, $T$ admits an injective sequence of fixed points $u_i \in K$ with
$r_i < \|u_i\| < R_i$ and strictly increasing norms. -/
theorem nehari_multiplicity_nat_increasing (hK : IsNondegenerateCone K)
    (hK_adm : (∃ v ∈ K, -v ∉ K) ∨ ¬ FiniteDimensional ℝ (Submodule.span ℝ K))
    (hTK : MapsTo T K K) (hT : IsCompletelyContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1)))
    (r R : ℕ → ℝ) (hstep : ∀ i, R i ≤ r (i + 1))
    (h1 : ∀ i, HasUniqueRadialMax K F T (r i) (R i : EReal))
    (hcond : ∀ i, HasNehariFixedPointConditions K F T (r i) (R i : EReal)) :
    ∃ u : ℕ → X, StrictMono (fun i ↦ ‖u i‖) ∧ Function.Injective u ∧
      ∀ i, u i ∈ K ∧ T (u i) = u i ∧ r i < ‖u i‖ ∧ ‖u i‖ < R i := by
  have hex : ∀ i : ℕ, ∃ w : X, w ∈ K ∧ T w = w ∧ r i < ‖w‖ ∧ ‖w‖ < R i := fun i ↦ by
    obtain ⟨w, _, hwK, hlt₁, hlt₂, hfix, _, _⟩ :=
      nehari_fixedPt_in_manifold_coe hK hK_adm hTK hT hF_cont (h1 i) (hcond i)
    exact ⟨w, hwK, hfix, hlt₁, hlt₂⟩
  choose u hu using hex
  have hmono : StrictMono (fun i ↦ ‖u i‖) := strictMono_nat_of_lt_succ fun i ↦
    lt_of_lt_of_le (hu i).2.2.2 ((hstep i).trans (hu (i + 1)).2.2.1.le)
  exact ⟨u, hmono, fun i j hij ↦ hmono.injective (congrArg norm hij), hu⟩

/-- **Countably infinite multiplicity with strictly decreasing norms**: given intervals
$(r_i, R_i)$ ($i \in \mathbb{N}$) satisfying $R_{i+1} \le r_i$ on each of which the Nehari
fixed-point hypotheses hold, $T$ admits an injective sequence of fixed points $u_i \in K$ with
$r_i < \|u_i\| < R_i$ and strictly decreasing norms. -/
theorem nehari_multiplicity_nat_decreasing (hK : IsNondegenerateCone K)
    (hK_adm : (∃ v ∈ K, -v ∉ K) ∨ ¬ FiniteDimensional ℝ (Submodule.span ℝ K))
    (hTK : MapsTo T K K) (hT : IsCompletelyContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1)))
    (r R : ℕ → ℝ) (hstep : ∀ i, R (i + 1) ≤ r i)
    (h1 : ∀ i, HasUniqueRadialMax K F T (r i) (R i : EReal))
    (hcond : ∀ i, HasNehariFixedPointConditions K F T (r i) (R i : EReal)) :
    ∃ u : ℕ → X, StrictAnti (fun i ↦ ‖u i‖) ∧ Function.Injective u ∧
      ∀ i, u i ∈ K ∧ T (u i) = u i ∧ r i < ‖u i‖ ∧ ‖u i‖ < R i := by
  have hex : ∀ i : ℕ, ∃ w : X, w ∈ K ∧ T w = w ∧ r i < ‖w‖ ∧ ‖w‖ < R i := fun i ↦ by
    obtain ⟨w, _, hwK, hlt₁, hlt₂, hfix, _, _⟩ :=
      nehari_fixedPt_in_manifold_coe hK hK_adm hTK hT hF_cont (h1 i) (hcond i)
    exact ⟨w, hwK, hfix, hlt₁, hlt₂⟩
  choose u hu using hex
  have hanti : StrictAnti (fun i ↦ ‖u i‖) := strictAnti_nat_of_succ_lt fun i ↦
    lt_of_lt_of_le (hu (i + 1)).2.2.2 ((hstep i).trans (hu i).2.2.1.le)
  exact ⟨u, hanti, fun i j hij ↦ hanti.injective (congrArg norm hij), hu⟩

end Multiplicity

end Papers.arxiv_2512_05055
