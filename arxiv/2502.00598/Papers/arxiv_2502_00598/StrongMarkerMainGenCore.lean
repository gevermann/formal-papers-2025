module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao and Tianhao Wang, "Strong marker
   sets and applications", arXiv:2502.00598 (v1), https://arxiv.org/abs/2502.00598. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.MarkerRegions
public import Papers.arxiv_2502_00598.GeneralPackages
public import Papers.arxiv_2502_00598.StrongMarkerZnGen

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clopen Slanted Markers, Axial Upper-Face Covering, and General Assembly Core

Formalizes the Section 6.3 core assembly ingredients of `main.tex`
(proof of `\label{thm:maingen}`):
1. Nested $\delta$-core radius sequence $\mu_0 = 2 D_1$,
   $\mu_{k+1} = \mu_k + \delta(n, d_0, v_{k+1})$ (`slantedMuSeq`).
2. Shift-equivariant clopen slanted marker layers $M_k \subseteq C_{\mu_k} \setminus C_{\mu_{k+1}}$
   and their union `slantedMarkerSet` (`isClopen_slantedMarkerSet`,
   `slantedMarkerSet_subset_deltaCoreSet`, `isOrbitSeparated_slantedMarkerSet`,
   `exists_shift_mem_slantedMarkerSet`, `exists_clopen_slantedMarker`).
3. Axial upper-face covering lemma for $M_0 = \tilde{M} \cap X$
   (`exists_shift_mem_inter_upperFaceUnion`).
4. Combined assembly theorem `exists_clopen_strongMarker_of_refined_axial` uniting $M_0$ and the
   slanted marker layers into a single clopen $d_0$-separated strong marker covering all axial and
   slanted generators, together with concrete non-vacuity witnesses on $F(2^{\mathbb{Z}^2})$.

## Main declarations

- `Arxiv250200598.slantedMuSeq`, `Arxiv250200598.slantedMuSeq_zero`,
  `Arxiv250200598.slantedMuSeq_succ`, `Arxiv250200598.slantedMuSeq_fin_succ`,
  `Arxiv250200598.slantedMuSeq_mono`, `Arxiv250200598.two_mul_le_slantedMuSeq`.
- `Arxiv250200598.normalizeRect`, `Arxiv250200598.slantedRectMarker`,
  `Arxiv250200598.slantedLayerSet`, `Arxiv250200598.slantedMarkerSet`,
  `Arxiv250200598.isClopen_slantedLayerSet`, `Arxiv250200598.isClopen_slantedMarkerSet`,
  `Arxiv250200598.slantedLayerSet_subset_deltaCoreSet_sdiff`,
  `Arxiv250200598.slantedMarkerSet_subset_deltaCoreSet`,
  `Arxiv250200598.isOrbitSeparated_slantedMarkerSet`,
  `Arxiv250200598.exists_shift_mem_slantedMarkerSet`,
  `Arxiv250200598.exists_clopen_slantedMarker`.
- `Arxiv250200598.exists_shift_mem_inter_upperFaceUnion`.
- `Arxiv250200598.clopen_strongMarker_union_spec`,
  `Arxiv250200598.exists_clopen_strongMarker_of_refined_axial`,
  `Arxiv250200598.exists_witness_slantedMarker`,
  `Arxiv250200598.exists_witness_strongMarker_of_refined_axial`.

## Source correspondence

- `main.tex` (Section 6.3, proof of `\label{thm:maingen}`):
  - Nested $\delta$-core sequence $\mu_k$: `slantedMuSeq`, `slantedMuSeq_fin_succ`,
    `slantedMuSeq_mono`, `two_mul_le_slantedMuSeq`.
  - Clopen slanted marker sets $M_1, \dots, M_{m_0}$: `slantedLayerSet`, `slantedMarkerSet`,
    `isClopen_slantedMarkerSet`, `slantedLayerSet_subset_deltaCoreSet_sdiff`,
    `slantedMarkerSet_subset_deltaCoreSet`, `isOrbitSeparated_slantedMarkerSet`,
    `exists_shift_mem_slantedMarkerSet`, `exists_clopen_slantedMarker`.
  - Axial upper-face covering for $M_0 = \tilde{M} \cap X$:
    `exists_shift_mem_inter_upperFaceUnion`.
  - Combined assembly of $M = M_0 \cup \bigcup_{k} M_k$:
    `exists_clopen_strongMarker_of_refined_axial`.

-/

@[expose] public section

namespace Papers.arxiv_2502_00598

open Combinatorics.Grid Descriptive

section NestedDeltaCoreParameters

/-- Inductive nested $\delta$-core radii $\mu_0 = 2 D_1$ and
$\mu_{k+1} = \mu_k + \delta(n, d_0, v_k)$ for $k < m_0$ (constant for $k \ge m_0$). -/
def slantedMuSeq {n m₀ : ℕ} (d₀ D₁ : ℕ) (vs : Fin m₀ → (Fin n → ℤ)) : ℕ → ℕ
  | 0 => 2 * D₁
  | k + 1 =>
    slantedMuSeq d₀ D₁ vs k + if h : k < m₀ then slantedDelta n d₀ (vs ⟨k, h⟩) else 0

/-- Base value `slantedMuSeq d₀ D₁ vs 0 = 2 * D₁`. -/
@[simp, grind =] lemma slantedMuSeq_zero {n m₀ : ℕ} (d₀ D₁ : ℕ) (vs : Fin m₀ → (Fin n → ℤ)) :
    slantedMuSeq d₀ D₁ vs 0 = 2 * D₁ := rfl

/-- Successor recurrence for `Arxiv250200598.slantedMuSeq`. -/
@[simp, grind =] lemma slantedMuSeq_succ {n m₀ : ℕ} (d₀ D₁ : ℕ) (vs : Fin m₀ → (Fin n → ℤ))
    (k : ℕ) :
    slantedMuSeq d₀ D₁ vs (k + 1) =
      slantedMuSeq d₀ D₁ vs k + if h : k < m₀ then slantedDelta n d₀ (vs ⟨k, h⟩) else 0 := rfl

/-- Step identity of `Arxiv250200598.slantedMuSeq` at an index `k : Fin m₀`. -/
lemma slantedMuSeq_fin_succ {n m₀ : ℕ} (d₀ D₁ : ℕ) (vs : Fin m₀ → (Fin n → ℤ)) (k : Fin m₀) :
    slantedMuSeq d₀ D₁ vs (k.val + 1) = slantedMuSeq d₀ D₁ vs k.val + slantedDelta n d₀ (vs k) := by
  simp [slantedMuSeq_succ, k.isLt]

/-- Monotonicity of `Arxiv250200598.slantedMuSeq`. -/
lemma slantedMuSeq_mono {n m₀ : ℕ} (d₀ D₁ : ℕ) (vs : Fin m₀ → (Fin n → ℤ)) :
    Monotone (slantedMuSeq d₀ D₁ vs) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

/-- Every term of `Arxiv250200598.slantedMuSeq` is at least $2 D_1$. -/
lemma two_mul_le_slantedMuSeq {n m₀ : ℕ} (d₀ D₁ : ℕ) (vs : Fin m₀ → (Fin n → ℤ)) (k : ℕ) :
    2 * D₁ ≤ slantedMuSeq d₀ D₁ vs k :=
  slantedMuSeq_mono d₀ D₁ vs (Nat.zero_le k)

end NestedDeltaCoreParameters

section SlantedClopenMarkers

private lemma intLInfDist_eq_intVecSupNorm {n : ℕ} (x y : Fin n → ℤ) :
    intLInfDist x y = intVecSupNorm (x - y) := by
  rw [intLInfDist_def, intLInfNorm_def, intVecSupNorm_def]

/-- Shifts a generalized integer rectangle $R$ by $-R.\mathrm{lower}$ so that its lower corner
lies at $0 \in \mathbb{Z}^n$. -/
def normalizeRect {n : ℕ} (R : GenIntRect n) : GenIntRect n where
  lower := fun _ ↦ 0
  upper := fun j ↦ R.upper j - R.lower j
  le := fun j ↦ by have := R.le j; omega

/-- Lower endpoint of `Arxiv250200598.normalizeRect`. -/
@[simp, grind =] lemma normalizeRect_lower {n : ℕ} (R : GenIntRect n) (j : Fin n) :
    (normalizeRect R).lower j = 0 := rfl

/-- Upper endpoint of `Arxiv250200598.normalizeRect`. -/
@[simp, grind =] lemma normalizeRect_upper {n : ℕ} (R : GenIntRect n) (j : Fin n) :
    (normalizeRect R).upper j = R.upper j - R.lower j := rfl

private lemma normalizeRect_sideCard {n : ℕ} (R : GenIntRect n) (j : Fin n) :
    (normalizeRect R).sideCard j = R.sideCard j := by
  rw [GenIntRect.sideCard_def, GenIntRect.sideCard_def]; simp [normalizeRect]

private lemma normalizeRect_shift_eq {n : ℕ}
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    {x : addFreePart Bool (Fin n → ℤ)} {g : Fin n → ℤ} (hg : g ∈ (reg x).toSet) :
    normalizeRect (reg (freeShift g x)) = normalizeRect (reg x) := by
  have hs := hshift x g hg
  ext j
  · rfl
  · dsimp only [normalizeRect]
    rw [congr_fun hs.1 j, congr_fun hs.2 j, Pi.sub_apply, Pi.sub_apply]; ring

private lemma isClopen_preimage_of_isLocallyConstant {n : ℕ}
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hreg : IsLocallyConstant reg) (S : Set (GenIntRect n)) :
    IsClopen (reg ⁻¹' S) :=
  ⟨by rw [← isOpen_compl_iff, ← Set.preimage_compl]; exact hreg Sᶜ, hreg S⟩

/-- Chosen slanted annular marker finset inside `R` for direction `v` and core radius `δ`
(returning `∅` if some side cardinality of `R` is strictly smaller than `2 * δ + 1`). -/
noncomputable def slantedRectMarker {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    {v : Fin n → ℤ} (hv : ∀ j : Fin n, v j ≠ 0) (δ : ℕ) (R : GenIntRect n) :
    Finset (Fin n → ℤ) :=
  if h : ∀ j : Fin n, 2 * δ + 1 ≤ R.sideCard j then
    (lem_1directionslanted2_of_delta hn hd₀ hv (deltaCoreRect R δ h)).choose
  else ∅

private lemma slantedRectMarker_eq_of_le {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    {v : Fin n → ℤ} (hv : ∀ j : Fin n, v j ≠ 0) {δ : ℕ} {R : GenIntRect n}
    (h : ∀ j : Fin n, 2 * δ + 1 ≤ R.sideCard j) :
    slantedRectMarker hn hd₀ hv δ R =
      (lem_1directionslanted2_of_delta hn hd₀ hv (deltaCoreRect R δ h)).choose :=
  dite_eq_left h

private lemma sideCard_of_mem_slantedRectMarker {n d₀ : ℕ} {hn : 1 ≤ n} {hd₀ : 1 ≤ d₀}
    {v : Fin n → ℤ} {hv : ∀ j : Fin n, v j ≠ 0} {δ : ℕ} {R : GenIntRect n} {u : Fin n → ℤ}
    (hu : u ∈ slantedRectMarker hn hd₀ hv δ R) :
    ∀ j : Fin n, 2 * δ + 1 ≤ R.sideCard j := by
  by_contra hnot
  have hempty : slantedRectMarker hn hd₀ hv δ R = ∅ := dite_eq_right hnot
  rw [hempty] at hu
  exact Finset.notMem_empty u hu

/-- The $k$-th clopen slanted marker layer $M_k \subseteq F(2^{\mathbb{Z}^n})$ associated to the
normalized region rectangles of `reg` and nested core radius `slantedMuSeq d₀ D₁ vs (k.val + 1)`. -/
noncomputable def slantedLayerSet {n d₀ m₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀) (D₁ : ℕ)
    (vs : Fin m₀ → (Fin n → ℤ)) (hvs : ∀ k j, vs k j ≠ 0)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n) (k : Fin m₀) :
    Set (addFreePart Bool (Fin n → ℤ)) :=
  {x | -(reg x).lower ∈
    slantedRectMarker hn hd₀ (hvs k) (slantedMuSeq d₀ D₁ vs (k.val + 1)) (normalizeRect (reg x))}

/-- The union $M_{\mathrm{slanted}} = \bigcup_{k : \mathrm{Fin}\,m_0} M_k$ of all clopen slanted
marker layers. -/
noncomputable def slantedMarkerSet {n d₀ m₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀) (D₁ : ℕ)
    (vs : Fin m₀ → (Fin n → ℤ)) (hvs : ∀ k j, vs k j ≠ 0)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n) :
    Set (addFreePart Bool (Fin n → ℤ)) :=
  ⋃ k : Fin m₀, slantedLayerSet hn hd₀ D₁ vs hvs reg k

/-- Membership characterization for `Arxiv250200598.slantedLayerSet`. -/
@[simp, grind =] lemma mem_slantedLayerSet_iff {n d₀ m₀ : ℕ} {hn : 1 ≤ n} {hd₀ : 1 ≤ d₀} {D₁ : ℕ}
    {vs : Fin m₀ → (Fin n → ℤ)} {hvs : ∀ k j, vs k j ≠ 0}
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} {k : Fin m₀}
    {x : addFreePart Bool (Fin n → ℤ)} :
    x ∈ slantedLayerSet hn hd₀ D₁ vs hvs reg k ↔
      -(reg x).lower ∈
        slantedRectMarker hn hd₀ (hvs k) (slantedMuSeq d₀ D₁ vs (k.val + 1))
          (normalizeRect (reg x)) := Iff.rfl

/-- Membership characterization for `Arxiv250200598.slantedMarkerSet`. -/
@[simp, grind =] lemma mem_slantedMarkerSet_iff {n d₀ m₀ : ℕ} {hn : 1 ≤ n} {hd₀ : 1 ≤ d₀}
    {D₁ : ℕ} {vs : Fin m₀ → (Fin n → ℤ)} {hvs : ∀ k j, vs k j ≠ 0}
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} {x : addFreePart Bool (Fin n → ℤ)} :
    x ∈ slantedMarkerSet hn hd₀ D₁ vs hvs reg ↔
      ∃ k : Fin m₀, x ∈ slantedLayerSet hn hd₀ D₁ vs hvs reg k := Set.mem_iUnion

/-- Each slanted marker layer `Arxiv250200598.slantedLayerSet` is clopen whenever `reg` is locally
constant. -/
theorem isClopen_slantedLayerSet {n d₀ m₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀) (D₁ : ℕ)
    (vs : Fin m₀ → (Fin n → ℤ)) (hvs : ∀ k j, vs k j ≠ 0)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} (hreg : IsLocallyConstant reg)
    (k : Fin m₀) :
    IsClopen (slantedLayerSet hn hd₀ D₁ vs hvs reg k) :=
  isClopen_preimage_of_isLocallyConstant hreg
    {R | -R.lower ∈
      slantedRectMarker hn hd₀ (hvs k) (slantedMuSeq d₀ D₁ vs (k.val + 1)) (normalizeRect R)}

/-- The union `Arxiv250200598.slantedMarkerSet` of all slanted marker layers is clopen whenever
`reg` is locally constant. -/
theorem isClopen_slantedMarkerSet {n d₀ m₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀) (D₁ : ℕ)
    (vs : Fin m₀ → (Fin n → ℤ)) (hvs : ∀ k j, vs k j ≠ 0)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} (hreg : IsLocallyConstant reg) :
    IsClopen (slantedMarkerSet hn hd₀ D₁ vs hvs reg) := by
  have heq : slantedMarkerSet hn hd₀ D₁ vs hvs reg =
      reg ⁻¹' {R | ∃ k : Fin m₀, -R.lower ∈
        slantedRectMarker hn hd₀ (hvs k) (slantedMuSeq d₀ D₁ vs (k.val + 1))
          (normalizeRect R)} := by
    ext x; simp
  rw [heq]
  exact isClopen_preimage_of_isLocallyConstant hreg _

/-- Layer containment: `slantedLayerSet ... k` lies inside the annular shell
`deltaCoreSet reg (μ k) \ deltaCoreSet reg (μ (k + 1))`. -/
theorem slantedLayerSet_subset_deltaCoreSet_sdiff {n d₀ m₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    (D₁ : ℕ) (vs : Fin m₀ → (Fin n → ℤ)) (hvs : ∀ k j, vs k j ≠ 0)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n) (k : Fin m₀) :
    slantedLayerSet hn hd₀ D₁ vs hvs reg k ⊆
      deltaCoreSet reg (slantedMuSeq d₀ D₁ vs k.val) \
        deltaCoreSet reg (slantedMuSeq d₀ D₁ vs (k.val + 1)) := by
  intro x hx
  have hcard := sideCard_of_mem_slantedRectMarker hx
  have hmem : -(reg x).lower ∈
      (lem_1directionslanted2_of_delta hn hd₀ (hvs k)
        (deltaCoreRect (normalizeRect (reg x)) (slantedMuSeq d₀ D₁ vs (k.val + 1)) hcard)).choose :=
    (slantedRectMarker_eq_of_le hn hd₀ (hvs k) hcard) ▸ hx
  have hspec :=
    (lem_1directionslanted2_of_delta hn hd₀ (hvs k)
      (deltaCoreRect (normalizeRect (reg x)) (slantedMuSeq d₀ D₁ vs (k.val + 1)) hcard)).choose_spec
  have hshell := hspec.1 hmem
  have hstep := slantedMuSeq_fin_succ d₀ D₁ vs k
  refine ⟨mem_deltaCoreSet_iff_bounds.mpr fun j ↦ ?_, fun hinner ↦ hshell.2 fun j ↦ ?_⟩
  · have hj := hshell.1 j
    simp only [deltaExt_lower, deltaExt_upper, deltaCoreRect_lower,
      deltaCoreRect_upper, normalizeRect, Pi.neg_apply, zero_add] at hj
    omega
  · have hj := mem_deltaCoreSet_iff_bounds.mp hinner j
    simp only [deltaCoreRect_lower, deltaCoreRect_upper, normalizeRect, Pi.neg_apply, zero_add]
    omega

/-- Every point of `Arxiv250200598.slantedMarkerSet` belongs to the outer $2 D_1$-core
`deltaCoreSet reg (2 * D₁)`. -/
theorem slantedMarkerSet_subset_deltaCoreSet {n d₀ m₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀) (D₁ : ℕ)
    (vs : Fin m₀ → (Fin n → ℤ)) (hvs : ∀ k j, vs k j ≠ 0)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n) :
    slantedMarkerSet hn hd₀ D₁ vs hvs reg ⊆ deltaCoreSet reg (2 * D₁) := by
  intro x hx
  obtain ⟨k, hxk⟩ := mem_slantedMarkerSet_iff.mp hx
  exact deltaCoreSet_anti reg (two_mul_le_slantedMuSeq d₀ D₁ vs k.val)
    (slantedLayerSet_subset_deltaCoreSet_sdiff hn hd₀ D₁ vs hvs reg k hxk).1

private lemma orbitDist_ge_of_layer_lt {n d₀ m₀ : ℕ} {hn : 1 ≤ n} {hd₀ : 1 ≤ d₀} {D₁ : ℕ}
    {vs : Fin m₀ → (Fin n → ℤ)} {hvs : ∀ k j, vs k j ≠ 0}
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    {k₁ k₂ : Fin m₀} (hlt : k₁.val < k₂.val) {x : addFreePart Bool (Fin n → ℤ)} {g : Fin n → ℤ}
    (hg : g ∈ (reg x).toSet)
    (hx : x ∈ slantedLayerSet hn hd₀ D₁ vs hvs reg k₁)
    (hy : freeShift g x ∈ slantedLayerSet hn hd₀ D₁ vs hvs reg k₂) :
    d₀ ≤ intVecSupNorm g := by
  let R₀ := normalizeRect (reg x)
  have hnorm_eq : normalizeRect (reg (freeShift g x)) = R₀ := normalizeRect_shift_eq hshift hg
  have hcard₁ := sideCard_of_mem_slantedRectMarker hx
  have hcard₂ : ∀ j : Fin n, 2 * slantedMuSeq d₀ D₁ vs (k₂.val + 1) + 1 ≤ R₀.sideCard j :=
    hnorm_eq ▸ sideCard_of_mem_slantedRectMarker hy
  have hx_mem : -(reg x).lower ∈
      (lem_1directionslanted2_of_delta hn hd₀ (hvs k₁)
        (deltaCoreRect R₀ (slantedMuSeq d₀ D₁ vs (k₁.val + 1)) hcard₁)).choose :=
    (slantedRectMarker_eq_of_le hn hd₀ (hvs k₁) hcard₁) ▸ hx
  have hy_mem : -(reg (freeShift g x)).lower ∈
      (lem_1directionslanted2_of_delta hn hd₀ (hvs k₂)
        (deltaCoreRect R₀ (slantedMuSeq d₀ D₁ vs (k₂.val + 1)) hcard₂)).choose := by
    have hy' : -(reg (freeShift g x)).lower ∈
        slantedRectMarker hn hd₀ (hvs k₂) (slantedMuSeq d₀ D₁ vs (k₂.val + 1)) R₀ :=
      hnorm_eq ▸ hy
    rwa [slantedRectMarker_eq_of_le hn hd₀ (hvs k₂) hcard₂] at hy'
  have hspec₁ :=
    (lem_1directionslanted2_of_delta hn hd₀ (hvs k₁)
      (deltaCoreRect R₀ (slantedMuSeq d₀ D₁ vs (k₁.val + 1)) hcard₁)).choose_spec
  have hspec₂ :=
    (lem_1directionslanted2_of_delta hn hd₀ (hvs k₂)
      (deltaCoreRect R₀ (slantedMuSeq d₀ D₁ vs (k₂.val + 1)) hcard₂)).choose_spec
  have hx_not_ext₂ : -(reg x).lower ∉
      (deltaExt (deltaCoreRect R₀ (slantedMuSeq d₀ D₁ vs (k₂.val + 1)) hcard₂)
        (slantedDelta n d₀ (vs k₂))).toSet := by
    intro hmem
    refine (hspec₁.1 hx_mem).2 fun j ↦ ?_
    have hj := hmem j
    have hstep₂ := slantedMuSeq_fin_succ d₀ D₁ vs k₂
    have hmono : slantedMuSeq d₀ D₁ vs (k₁.val + 1) ≤ slantedMuSeq d₀ D₁ vs k₂.val :=
      slantedMuSeq_mono d₀ D₁ vs (by omega)
    simp only [deltaExt_lower, deltaExt_upper, deltaCoreRect_lower,
      deltaCoreRect_upper] at hj ⊢
    omega
  have hdist := hspec₂.2.2.1 _ hy_mem _ hx_not_ext₂
  rw [intLInfDist_eq_intVecSupNorm] at hdist
  have hsub : -(reg (freeShift g x)).lower - -(reg x).lower = g := by
    rw [(hshift x g hg).1]; ext j; simp
  rwa [hsub] at hdist

/-- For shift-equivariant `reg` and $d_0 \le 2 D_1$, `Arxiv250200598.slantedMarkerSet` is
$d_0$-orbit-separated. -/
theorem isOrbitSeparated_slantedMarkerSet {n d₀ m₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀) {D₁ : ℕ}
    (hd₀_le : d₀ ≤ 2 * D₁) (vs : Fin m₀ → (Fin n → ℤ)) (hvs : ∀ k j, vs k j ≠ 0)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g) :
    IsOrbitSeparated d₀ (slantedMarkerSet hn hd₀ D₁ vs hvs reg) := by
  intro x hx y hy hne horb
  obtain ⟨g, rfl⟩ := horb
  rw [orbitDist_freeShift_eq, Nat.cast_le]
  by_cases hg : g ∈ (reg x).toSet
  · obtain ⟨k₁, hxk₁⟩ := mem_slantedMarkerSet_iff.mp hx
    obtain ⟨k₂, hyk₂⟩ := mem_slantedMarkerSet_iff.mp hy
    rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
    · exact orbitDist_ge_of_layer_lt hshift hlt hg hxk₁ hyk₂
    · have hk : k₁ = k₂ := Fin.ext heq; subst hk
      let R₀ := normalizeRect (reg x)
      have hnorm_eq : normalizeRect (reg (freeShift g x)) = R₀ := normalizeRect_shift_eq hshift hg
      have hcard := sideCard_of_mem_slantedRectMarker hxk₁
      have hx_mem : -(reg x).lower ∈
          (lem_1directionslanted2_of_delta hn hd₀ (hvs k₁)
            (deltaCoreRect R₀ (slantedMuSeq d₀ D₁ vs (k₁.val + 1)) hcard)).choose :=
        (slantedRectMarker_eq_of_le hn hd₀ (hvs k₁) hcard) ▸ hxk₁
      have hy_mem : -(reg (freeShift g x)).lower ∈
          (lem_1directionslanted2_of_delta hn hd₀ (hvs k₁)
            (deltaCoreRect R₀ (slantedMuSeq d₀ D₁ vs (k₁.val + 1)) hcard)).choose := by
        have hy' : -(reg (freeShift g x)).lower ∈
            slantedRectMarker hn hd₀ (hvs k₁) (slantedMuSeq d₀ D₁ vs (k₁.val + 1)) R₀ :=
          hnorm_eq ▸ hyk₂
        rwa [slantedRectMarker_eq_of_le hn hd₀ (hvs k₁) hcard] at hy'
      have hsub : -(reg (freeShift g x)).lower - -(reg x).lower = g := by
        rw [(hshift x g hg).1]; ext j; simp
      have hne_pt : -(reg (freeShift g x)).lower ≠ -(reg x).lower := fun heq_pt ↦ by
        have hg0 : g = 0 := by rw [← hsub, heq_pt, sub_self]
        exact hne (by rw [hg0, freeShift_zero])
      have hdist :=
        (lem_1directionslanted2_of_delta hn hd₀ (hvs k₁)
          (deltaCoreRect R₀ (slantedMuSeq d₀ D₁ vs (k₁.val + 1)) hcard)).choose_spec.2.1
          _ hy_mem _ hx_mem hne_pt
      rwa [intLInfDist_eq_intVecSupNorm, hsub] at hdist
    · have hng : -g ∈ (reg (freeShift g x)).toSet := by
        have hs := hshift x g hg
        have hxcore := slantedMarkerSet_subset_deltaCoreSet hn hd₀ D₁ vs hvs reg hx
        intro j
        have h0j := mem_deltaCoreSet_iff_bounds.mp hxcore j
        rw [congr_fun hs.1 j, congr_fun hs.2 j, Pi.sub_apply, Pi.sub_apply, Pi.neg_apply]
        omega
      have hfx : freeShift (-g) (freeShift g x) = x := freeShift_neg_add g x
      have hge := orbitDist_ge_of_layer_lt hshift hgt hng hyk₂ (hfx.symm ▸ hxk₁)
      rwa [intVecSupNorm_neg] at hge
  · have hxcore := slantedMarkerSet_subset_deltaCoreSet hn hd₀ D₁ vs hvs reg hx
    exact hd₀_le.trans (le_of_lt (hxcore g hg))

private lemma exists_slanted_shift_near {n d₀ D₁ Δ m₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    (hΔ_even : Even Δ) (vs : Fin m₀ → (Fin n → ℤ)) (hvs : ∀ k j, vs k j ≠ 0)
    (hΔ_big : ∀ k : Fin m₀,
      2 ^ (n + 1) * (slantedMuSeq d₀ D₁ vs (k.val + 1) + 1) * intVecSupNorm (vs k) < Δ)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x j, (reg x).sideCard j = Δ ∨ (reg x).sideCard j = Δ + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    (k : Fin m₀) (x : addFreePart Bool (Fin n → ℤ)) (s : ℤ) :
    ∃ c : ℤ,
      s - ((Δ / 2 : ℕ) : ℤ) - (Δ : ℤ) ≤ c ∧ c ≤ s + ((Δ / 2 : ℕ) : ℤ) + (Δ : ℤ) ∧
        freeShift (c • vs k) x ∈ slantedLayerSet hn hd₀ D₁ vs hvs reg k := by
  have hside_ge : ∀ z j, Δ ≤ (reg z).sideCard j := fun z j ↦ by
    rcases hside z j with h | h <;> omega
  obtain ⟨a₀, ha₀_lo, ha₀_hi, ha₀_core⟩ := lem_hit hn hΔ_even reg hzero hside_ge hshift
    (vs k) (hvs k) (hΔ_big k) (freeShift (s • vs k) x)
  let y := freeShift (a₀ • vs k) (freeShift (s • vs k) x)
  have hnorm_pos : 1 ≤ intVecSupNorm (vs k) :=
    (Nat.succ_le_of_lt (Int.natAbs_pos.mpr (hvs k ⟨0, hn⟩))).trans
      (natAbs_le_intVecSupNorm (vs k) ⟨0, hn⟩)
  have hpow : 4 ≤ 2 ^ (n + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hcard : ∀ j : Fin n,
      2 * slantedMuSeq d₀ D₁ vs (k.val + 1) + 1 ≤ (normalizeRect (reg y)).sideCard j := by
    intro j
    rw [normalizeRect_sideCard]
    have hbig := hΔ_big k
    have hmul1 : 4 * (slantedMuSeq d₀ D₁ vs (k.val + 1) + 1) ≤
        2 ^ (n + 1) * (slantedMuSeq d₀ D₁ vs (k.val + 1) + 1) :=
      Nat.mul_le_mul_right _ hpow
    have hmul2 : 2 ^ (n + 1) * (slantedMuSeq d₀ D₁ vs (k.val + 1) + 1) ≤
        2 ^ (n + 1) * (slantedMuSeq d₀ D₁ vs (k.val + 1) + 1) * intVecSupNorm (vs k) :=
      Nat.le_mul_of_pos_right _ hnorm_pos
    have hge := hside_ge y j
    omega
  have hy_in_core : -(reg y).lower ∈
      (deltaCoreRect (normalizeRect (reg y)) (slantedMuSeq d₀ D₁ vs (k.val + 1)) hcard).toSet := by
    intro j
    have hb := mem_deltaCoreSet_iff_bounds.mp ha₀_core j
    dsimp only [y]
    simp only [deltaCoreRect_lower, deltaCoreRect_upper, normalizeRect, Pi.neg_apply, zero_add]
    omega
  have hspec :=
    (lem_1directionslanted2_of_delta hn hd₀ (hvs k)
      (deltaCoreRect (normalizeRect (reg y)) (slantedMuSeq d₀ D₁ vs (k.val + 1)) hcard)).choose_spec
  obtain ⟨a', ha'⟩ := hspec.2.2.2 (-(reg y).lower) hy_in_core
  have ha'_rect : a' • vs k ∈ (reg y).toSet := by
    intro j
    have hj := (hspec.1 ha').1 j
    have hstep := slantedMuSeq_fin_succ d₀ D₁ vs k
    simp only [deltaExt_lower, deltaExt_upper, deltaCoreRect_lower,
      deltaCoreRect_upper, normalizeRect, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, zero_add] at hj ⊢
    omega
  have ha'_abs : a'.natAbs ≤ Δ := by
    let j₀ : Fin n := ⟨0, hn⟩
    have h0 := hzero y j₀; have ha'0 := ha'_rect j₀; have hs0 := hside y j₀
    rw [GenIntRect.sideCard_def] at hs0
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h0 ha'0
    have hprod_le : (a' * vs k j₀).natAbs ≤ Δ := by omega
    have hv0_pos : 1 ≤ (vs k j₀).natAbs := Int.natAbs_pos.mpr (hvs k j₀)
    have hmul_le : a'.natAbs ≤ a'.natAbs * (vs k j₀).natAbs := Nat.le_mul_of_pos_right _ hv0_pos
    rw [← Int.natAbs_mul] at hmul_le
    exact hmul_le.trans hprod_le
  have hshift_eq : freeShift ((s + a₀ + a') • vs k) x = freeShift (a' • vs k) y := by
    dsimp only [y]
    rw [← freeShift_add, ← freeShift_add, ← add_smul, ← add_smul]
    congr 2; ring
  have hz_mem : freeShift ((s + a₀ + a') • vs k) x ∈
      slantedLayerSet hn hd₀ D₁ vs hvs reg k := by
    rw [hshift_eq, mem_slantedLayerSet_iff, normalizeRect_shift_eq hshift ha'_rect,
      slantedRectMarker_eq_of_le hn hd₀ (hvs k) hcard]
    have hlow : -(reg (freeShift (a' • vs k) y)).lower = -(reg y).lower + a' • vs k := by
      rw [(hshift y (a' • vs k) ha'_rect).1]; ext j; simp; ring
    rwa [hlow]
  exact ⟨s + a₀ + a', by omega, by omega, hz_mem⟩

/-- Bounded positive and negative hitting of `Arxiv250200598.slantedMarkerSet` along every slanted
generator `vs k` within $4 \Delta + 2$ steps. -/
theorem exists_shift_mem_slantedMarkerSet {n d₀ D₁ Δ m₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    (hΔ_even : Even Δ) (vs : Fin m₀ → (Fin n → ℤ)) (hvs : ∀ k j, vs k j ≠ 0)
    (hΔ_big : ∀ k : Fin m₀,
      2 ^ (n + 1) * (slantedMuSeq d₀ D₁ vs (k.val + 1) + 1) * intVecSupNorm (vs k) < Δ)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x j, (reg x).sideCard j = Δ ∨ (reg x).sideCard j = Δ + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    (k : Fin m₀) (x : addFreePart Bool (Fin n → ℤ)) :
    (∃ a ≤ 4 * Δ + 2, freeShift ((a : ℤ) • vs k) x ∈ slantedMarkerSet hn hd₀ D₁ vs hvs reg) ∧
    (∃ b ≤ 4 * Δ + 2, freeShift (-(b : ℤ) • vs k) x ∈ slantedMarkerSet hn hd₀ D₁ vs hvs reg) := by
  constructor
  · obtain ⟨c, hc_lo, hc_hi, hc_mem⟩ :=
      exists_slanted_shift_near hn hd₀ hΔ_even vs hvs hΔ_big hzero hside hshift k x (2 * (Δ : ℤ))
    refine ⟨c.toNat, by omega, mem_slantedMarkerSet_iff.mpr ⟨k, ?_⟩⟩
    rwa [show ((c.toNat : ℕ) : ℤ) = c by omega]
  · obtain ⟨c, hc_lo, hc_hi, hc_mem⟩ :=
      exists_slanted_shift_near hn hd₀ hΔ_even vs hvs hΔ_big hzero hside hshift k x (-(2 * (Δ : ℤ)))
    refine ⟨(-c).toNat, by omega, mem_slantedMarkerSet_iff.mpr ⟨k, ?_⟩⟩
    rwa [show -(((-c).toNat : ℕ) : ℤ) = c by omega]

/-- Existence of a clopen $d_0$-separated marker set inside the outer $2 D_1$-core covering all
slanted generators `vs k` positively and negatively within $4 (q D_1) + 2$ steps. -/
theorem exists_clopen_slantedMarker {n d₀ D₁ q m₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    (hD₁ : d₀ + 1 ≤ D₁) (hΔ_even : Even (q * D₁))
    (vs : Fin m₀ → (Fin n → ℤ)) (hvs : ∀ k j, vs k j ≠ 0)
    (hΔ_big : ∀ k : Fin m₀,
      2 ^ (n + 1) * (slantedMuSeq d₀ D₁ vs (k.val + 1) + 1) * intVecSupNorm (vs k) < q * D₁)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n)
    (hreg_lc : IsLocallyConstant reg)
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x j, (reg x).sideCard j = q * D₁ ∨ (reg x).sideCard j = q * D₁ + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g) :
    ∃ M : Set (addFreePart Bool (Fin n → ℤ)),
      IsClopen M ∧
      M ⊆ deltaCoreSet reg (2 * D₁) ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℕ∞) ≤ orbitDist x y) ∧
      (∀ k : Fin m₀, ∀ x : addFreePart Bool (Fin n → ℤ),
        (∃ a ≤ 4 * (q * D₁) + 2, freeShift ((a : ℤ) • vs k) x ∈ M) ∧
        (∃ b ≤ 4 * (q * D₁) + 2, freeShift (-(b : ℤ) • vs k) x ∈ M)) :=
  ⟨slantedMarkerSet hn hd₀ D₁ vs hvs reg,
    isClopen_slantedMarkerSet hn hd₀ D₁ vs hvs hreg_lc,
    slantedMarkerSet_subset_deltaCoreSet hn hd₀ D₁ vs hvs reg,
    isOrbitSeparated_slantedMarkerSet hn hd₀ (by omega) vs hvs hshift,
    fun k x ↦ exists_shift_mem_slantedMarkerSet hn hd₀ hΔ_even vs hvs hΔ_big hzero hside hshift k x⟩

end SlantedClopenMarkers

section AxialUpperFaceCovering

private lemma exists_signed_shift_mem_inter_upperFaceUnion {n D₁ q : ℕ} (hD₁ : 1 ≤ D₁) (hq : 1 ≤ q)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x j, (reg x).sideCard j = q * D₁ ∨ (reg x).sideCard j = q * D₁ + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    {M_tilde : Set (addFreePart Bool (Fin n → ℤ))} {i : Fin n} {α : ℤ}
    (hα : α ≠ 0) (hα_le : α.natAbs ≤ D₁)
    (hcov : ∀ z : addFreePart Bool (Fin n → ℤ),
      ∃ g ∈ (refineRegionMap D₁ q reg z).toSet,
        (∃ c : ℤ, g = c • (α • stdBasisVec n i)) ∧ freeShift g z ∈ M_tilde)
    (x : addFreePart Bool (Fin n → ℤ)) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ k ≤ 3 * (q * D₁) + 3,
      freeShift ((s * (k : ℤ) * (α.natAbs : ℤ)) • stdBasisVec n i) x ∈
        M_tilde ∩ upperFaceUnion D₁ q reg := by
  let x₁ := freeShift ((s * ((D₁ + 1 : ℕ) : ℤ)) • stdBasisVec n i) x
  obtain ⟨u₁, u₂, hu₁, hu₂, hX₁, hX₂⟩ :=
    exists_shift_mem_upperFaceUnion hD₁ hq hzero hside hshift x₁ i
  have hu_ex : ∃ u : ℕ, u ≤ q * D₁ + 1 ∧
      freeShift ((s * ((D₁ + 1 + u : ℕ) : ℤ)) • stdBasisVec n i) x ∈ upperFaceUnion D₁ q reg := by
    rcases hs with rfl | rfl
    · refine ⟨u₁, hu₁, ?_⟩
      rwa [show freeShift ((1 * ((D₁ + 1 + u₁ : ℕ) : ℤ)) • stdBasisVec n i) x =
          freeShift ((u₁ : ℤ) • stdBasisVec n i) x₁ by
        dsimp only [x₁]; rw [← freeShift_add, ← add_smul]; congr 2; push_cast; ring]
    · refine ⟨u₂, hu₂, ?_⟩
      rwa [show freeShift ((-1 * ((D₁ + 1 + u₂ : ℕ) : ℤ)) • stdBasisVec n i) x =
          freeShift ((-(u₂ : ℤ)) • stdBasisVec n i) x₁ by
        dsimp only [x₁]; rw [← freeShift_add, ← add_smul]; congr 2; push_cast; ring]
  obtain ⟨u, hu_le, hyX⟩ := hu_ex
  let B : ℤ := s * ((D₁ + 1 + u : ℕ) : ℤ)
  let y := freeShift (B • stdBasisVec n i) x
  let U := refineRegionMap D₁ q reg y
  have hU0 : (0 : Fin n → ℤ) ∈ U.toSet := zero_mem_refineRegionMap hD₁ hq hzero hside y
  have hU0i := hU0 i; simp only [Pi.zero_apply] at hU0i
  have hUside : U.sideCard i = D₁ ∨ U.sideCard i = D₁ + 1 :=
    refineRegionMap_sideCard hD₁ hq hzero hside y i
  rw [GenIntRect.sideCard_def] at hUside
  have hD₁_le_qD₁ : D₁ ≤ q * D₁ := Nat.le_mul_of_pos_left D₁ hq
  let A : ℤ := (α.natAbs : ℤ)
  have hA_pos : 0 < A := by dsimp only [A]; have := Int.natAbs_pos.mpr hα; omega
  let L : ℤ := B + U.lower i
  let r : ℤ := (-L) % A
  have hr_nn : 0 ≤ r := Int.emod_nonneg (-L) (ne_of_gt hA_pos)
  have hr_lt : r < A := Int.emod_lt_of_pos (-L) hA_pos
  have hdvd_Lr : A ∣ L + r := ⟨-((-L) / A), by
    dsimp only [r]; rw [Int.emod_def]; ring⟩
  let t₀ : ℤ := U.lower i + r
  have ht₀_mem : t₀ • stdBasisVec n i ∈ U.toSet := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one]
      dsimp only [t₀, A] at hr_nn hr_lt ⊢; omega
    · simpa [stdBasisVec_ne hji] using hU0 j
  let z := freeShift (t₀ • stdBasisVec n i) y
  obtain ⟨g, hg_mem, ⟨c, rfl⟩, hw_M⟩ := hcov z
  have hcomb_mem : (t₀ • stdBasisVec n i) + (c • (α • stdBasisVec n i)) ∈ U.toSet := by
    have href := refineRegionMap_shift hD₁ hq hzero hside hshift y _ ht₀_mem
    intro j
    have hgj := hg_mem j
    have hlo : (refineRegionMap D₁ q reg z).lower j = U.lower j - (t₀ • stdBasisVec n i) j :=
      congr_fun href.1 j
    have hhi : (refineRegionMap D₁ q reg z).upper j = U.upper j - (t₀ • stdBasisVec n i) j :=
      congr_fun href.2 j
    change U.lower j ≤ (t₀ • stdBasisVec n i) j + (c • (α • stdBasisVec n i)) j ∧
      (t₀ • stdBasisVec n i) j + (c • (α • stdBasisVec n i)) j ≤ U.upper j
    omega
  have hw_X : freeShift (c • (α • stdBasisVec n i)) z ∈ upperFaceUnion D₁ q reg := by
    rw [show freeShift (c • (α • stdBasisVec n i)) z =
        freeShift (t₀ • stdBasisVec n i + c • (α • stdBasisVec n i)) y by
      dsimp only [z]; rw [← freeShift_add, add_comm]]
    exact upperFaceUnion_closed_under_refined hD₁ hq hzero hside hshift hyX hcomb_mem
  let total : ℤ := L + r + c * α
  have htotal_eq : total = B + (t₀ + c * α) := by dsimp only [total, L, t₀]; ring
  have hcomb_i := hcomb_mem i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one] at hcomb_i
  have hstotal_bounds : 1 ≤ s * total ∧ s * total ≤ ((3 * (q * D₁) + 3 : ℕ) : ℤ) := by
    rw [htotal_eq]; rcases hs with rfl | rfl <;> (dsimp only [B]; push_cast; omega)
  have hdvd_α : A ∣ α := by
    rcases Int.natAbs_eq α with h | h
    · exact ⟨1, by dsimp only [A]; omega⟩
    · exact ⟨-1, by dsimp only [A]; omega⟩
  have hdvd_stotal : A ∣ s * total :=
    dvd_mul_of_dvd_right (dvd_add hdvd_Lr (dvd_mul_of_dvd_right hdvd_α c)) s
  obtain ⟨m, hm⟩ := hdvd_stotal
  have hm_pos : 1 ≤ m := by
    by_contra hle; have hm0 : m ≤ 0 := by omega
    have : A * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hA_pos) hm0
    omega
  have hm_le : m ≤ ((3 * (q * D₁) + 3 : ℕ) : ℤ) := by
    have : m ≤ A * m := le_mul_of_one_le_left (by omega) (by omega)
    omega
  refine ⟨m.toNat, by omega, ?_⟩
  have hvec_eq : (s * ((m.toNat : ℕ) : ℤ) * (α.natAbs : ℤ)) • stdBasisVec n i =
      (B + t₀ + c * α) • stdBasisVec n i := by
    congr 1
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
    have hm_cast : ((m.toNat : ℕ) : ℤ) = m := by omega
    calc s * ((m.toNat : ℕ) : ℤ) * (α.natAbs : ℤ)
        = s * (A * m) := by rw [hm_cast]; dsimp only [A]; ring
      _ = s * (s * total) := by rw [← hm]
      _ = (s * s) * total := by ring
      _ = total := by rw [hss, one_mul]
      _ = B + t₀ + c * α := by rw [htotal_eq]; ring
  have hshift_eq : freeShift ((s * ((m.toNat : ℕ) : ℤ) * (α.natAbs : ℤ)) • stdBasisVec n i) x =
      freeShift (c • (α • stdBasisVec n i)) z := by
    rw [hvec_eq]
    dsimp only [z, y]
    rw [← freeShift_add, ← freeShift_add]
    congr 1; ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hshift_eq]
  exact ⟨hw_M, hw_X⟩

/-- Axial upper-face covering lemma: if `M_tilde` hits every $(\alpha \mathbf{e}_i)$-line inside
every refined $F$-class of `refineRegionMap D₁ q reg` (with $0 < |\alpha| \le D_1$), then
`M_tilde ∩ upperFaceUnion D₁ q reg` hits every $(\alpha \mathbf{e}_i)$-orbit positively and
negatively within $3 (q D_1) + 3$ steps. -/
theorem exists_shift_mem_inter_upperFaceUnion {n D₁ q : ℕ} (hD₁ : 1 ≤ D₁) (hq : 1 ≤ q)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x j, (reg x).sideCard j = q * D₁ ∨ (reg x).sideCard j = q * D₁ + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    {M_tilde : Set (addFreePart Bool (Fin n → ℤ))} {i : Fin n} {α : ℤ}
    (hα : α ≠ 0) (hα_le : α.natAbs ≤ D₁)
    (hcov : ∀ z : addFreePart Bool (Fin n → ℤ),
      ∃ g ∈ (refineRegionMap D₁ q reg z).toSet,
        (∃ c : ℤ, g = c • (α • stdBasisVec n i)) ∧ freeShift g z ∈ M_tilde)
    (x : addFreePart Bool (Fin n → ℤ)) :
    (∃ a ≤ 3 * (q * D₁) + 3,
      freeShift ((a : ℤ) • (α • stdBasisVec n i)) x ∈ M_tilde ∩ upperFaceUnion D₁ q reg) ∧
    (∃ b ≤ 3 * (q * D₁) + 3,
      freeShift (-(b : ℤ) • (α • stdBasisVec n i)) x ∈ M_tilde ∩ upperFaceUnion D₁ q reg) := by
  let s₀ : ℤ := if 0 < α then 1 else -1
  have hs₀ : s₀ = 1 ∨ s₀ = -1 := by dsimp only [s₀]; split_ifs <;> [left; right] <;> rfl
  have hs₀_neg : -s₀ = 1 ∨ -s₀ = -1 := by rcases hs₀ with h | h <;> rw [h] <;> decide
  have hs₀_mul : s₀ * (α.natAbs : ℤ) = α := by
    dsimp only [s₀]; split_ifs with h <;> omega
  constructor
  · obtain ⟨a, ha_le, ha_mem⟩ :=
      exists_signed_shift_mem_inter_upperFaceUnion hD₁ hq hzero hside hshift hα hα_le hcov x
        s₀ hs₀
    refine ⟨a, ha_le, ?_⟩
    rwa [show (a : ℤ) • (α • stdBasisVec n i) =
        (s₀ * (a : ℤ) * (α.natAbs : ℤ)) • stdBasisVec n i by
      rw [smul_smul]; congr 1
      calc (a : ℤ) * α = (a : ℤ) * (s₀ * (α.natAbs : ℤ)) := by rw [hs₀_mul]
        _ = s₀ * (a : ℤ) * (α.natAbs : ℤ) := by ring]
  · obtain ⟨b, hb_le, hb_mem⟩ :=
      exists_signed_shift_mem_inter_upperFaceUnion hD₁ hq hzero hside hshift hα hα_le hcov x
        (-s₀) hs₀_neg
    refine ⟨b, hb_le, ?_⟩
    rwa [show -(b : ℤ) • (α • stdBasisVec n i) =
        (-s₀ * (b : ℤ) * (α.natAbs : ℤ)) • stdBasisVec n i by
      rw [smul_smul]; congr 1
      calc -(b : ℤ) * α = -(b : ℤ) * (s₀ * (α.natAbs : ℤ)) := by rw [hs₀_mul]
        _ = -s₀ * (b : ℤ) * (α.natAbs : ℤ) := by ring]

end AxialUpperFaceCovering

section CombinedAssemblyAndWitnesses

/-- Explicit assembly specification: for a locally constant shift-equivariant region map `reg` of
side cardinalities $q D_1$ or $q D_1 + 1$ (even and sufficiently large relative to `slantedMuSeq`)
and a clopen $d_0$-separated axial marker set `M_tilde` covering every axial generator line inside
every refined $F$-class, the union `(M_tilde ∩ upperFaceUnion D₁ q reg) ∪ slantedMarkerSet ...` is
a clopen $d_0$-separated strong marker covering every slanted and axial generator positively and
negatively within $4 (q D_1) + 2$ steps. -/
theorem clopen_strongMarker_union_spec {n d₀ D₁ q m₀ : ℕ}
    (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀) (hD₁ : d₀ + 1 ≤ D₁) (hq : 1 ≤ q) (hΔ_even : Even (q * D₁))
    (vs : Fin m₀ → (Fin n → ℤ)) (hvs : ∀ k j, vs k j ≠ 0)
    (hΔ_big : ∀ k : Fin m₀,
      2 ^ (n + 1) * (slantedMuSeq d₀ D₁ vs (k.val + 1) + 1) * intVecSupNorm (vs k) < q * D₁)
    (m : Fin n → ℕ) (α : (i : Fin n) → Fin (m i) → ℤ)
    (hα : ∀ (i : Fin n) (j : Fin (m i)), α i j ≠ 0)
    (hα_le : ∀ (i : Fin n) (j : Fin (m i)), (α i j).natAbs ≤ D₁)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n)
    (hreg_lc : IsLocallyConstant reg)
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x j, (reg x).sideCard j = q * D₁ ∨ (reg x).sideCard j = q * D₁ + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    (M_tilde : Set (addFreePart Bool (Fin n → ℤ)))
    (hM_clopen : IsClopen M_tilde)
    (hM_sep : ∀ x ∈ M_tilde, ∀ y ∈ M_tilde, x ≠ y → SameOrbit x y → (d₀ : ℕ∞) ≤ orbitDist x y)
    (hM_cov : ∀ (i : Fin n) (j : Fin (m i)) (z : addFreePart Bool (Fin n → ℤ)),
      ∃ g ∈ (refineRegionMap D₁ q reg z).toSet,
        (∃ c : ℤ, g = c • (α i j • stdBasisVec n i)) ∧ freeShift g z ∈ M_tilde) :
    let M := (M_tilde ∩ upperFaceUnion D₁ q reg) ∪ slantedMarkerSet hn hd₀ D₁ vs hvs reg
    IsClopen M ∧
    (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℕ∞) ≤ orbitDist x y) ∧
    (∀ k : Fin m₀, ∀ x : addFreePart Bool (Fin n → ℤ),
      (∃ a ≤ 4 * (q * D₁) + 2, freeShift ((a : ℤ) • vs k) x ∈ M) ∧
      (∃ b ≤ 4 * (q * D₁) + 2, freeShift (-(b : ℤ) • vs k) x ∈ M)) ∧
    (∀ (i : Fin n) (j : Fin (m i)) (x : addFreePart Bool (Fin n → ℤ)),
      (∃ a ≤ 4 * (q * D₁) + 2, freeShift ((a : ℤ) • (α i j • stdBasisVec n i)) x ∈ M) ∧
      (∃ b ≤ 4 * (q * D₁) + 2, freeShift (-(b : ℤ) • (α i j • stdBasisVec n i)) x ∈ M)) := by
  have hD₁_pos : 1 ≤ D₁ := by omega
  have hΔ_ge2 : 2 ≤ q * D₁ := (by omega : 2 ≤ D₁).trans (Nat.le_mul_of_pos_left D₁ hq)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hM_clopen.inter (isClopen_upperFaceUnion D₁ q hreg_lc)).union
      (isClopen_slantedMarkerSet hn hd₀ D₁ vs hvs hreg_lc)
  · intro x hx y hy hne horb
    rcases hx with hx₀ | hxs <;> rcases hy with hy₀ | hys
    · exact hM_sep x hx₀.1 y hy₀.1 hne horb
    · exact orbitDist_ge_of_upperFaceUnion_of_deltaCoreSet hD₁_pos hq hzero hside hshift
        hx₀.2 (slantedMarkerSet_subset_deltaCoreSet hn hd₀ D₁ vs hvs reg hys) horb hD₁
    · rw [orbitDist_symm]
      exact orbitDist_ge_of_upperFaceUnion_of_deltaCoreSet hD₁_pos hq hzero hside hshift
        hy₀.2 (slantedMarkerSet_subset_deltaCoreSet hn hd₀ D₁ vs hvs reg hxs) horb.symm hD₁
    · exact isOrbitSeparated_slantedMarkerSet hn hd₀ (by omega) vs hvs hshift x hxs y hys hne horb
  · intro k x
    obtain ⟨⟨a, ha_le, ha_mem⟩, ⟨b, hb_le, hb_mem⟩⟩ :=
      exists_shift_mem_slantedMarkerSet hn hd₀ hΔ_even vs hvs hΔ_big hzero hside hshift k x
    exact ⟨⟨a, ha_le, Or.inr ha_mem⟩, ⟨b, hb_le, Or.inr hb_mem⟩⟩
  · intro i j x
    obtain ⟨⟨a, ha_le, ha_mem⟩, ⟨b, hb_le, hb_mem⟩⟩ :=
      exists_shift_mem_inter_upperFaceUnion hD₁_pos hq hzero hside hshift (hα i j) (hα_le i j)
        (hM_cov i j) x
    exact ⟨⟨a, by omega, Or.inl ha_mem⟩, ⟨b, by omega, Or.inl hb_mem⟩⟩

/-- Combined clopen strong marker assembly theorem: given a locally constant shift-equivariant
region map `reg` of side cardinalities $q D_1$ or $q D_1 + 1$ (even and sufficiently large relative
to `slantedMuSeq`) and a clopen $d_0$-separated axial marker set `M_tilde` covering every axial
generator line inside every refined $F$-class, there exists a clopen $d_0$-separated strong marker
covering every slanted and axial generator positively and negatively within $4 (q D_1) + 2$
steps. -/
theorem exists_clopen_strongMarker_of_refined_axial {n d₀ D₁ q m₀ : ℕ}
    (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀) (hD₁ : d₀ + 1 ≤ D₁) (hq : 1 ≤ q) (hΔ_even : Even (q * D₁))
    (vs : Fin m₀ → (Fin n → ℤ)) (hvs : ∀ k j, vs k j ≠ 0)
    (hΔ_big : ∀ k : Fin m₀,
      2 ^ (n + 1) * (slantedMuSeq d₀ D₁ vs (k.val + 1) + 1) * intVecSupNorm (vs k) < q * D₁)
    (m : Fin n → ℕ) (α : (i : Fin n) → Fin (m i) → ℤ)
    (hα : ∀ (i : Fin n) (j : Fin (m i)), α i j ≠ 0)
    (hα_le : ∀ (i : Fin n) (j : Fin (m i)), (α i j).natAbs ≤ D₁)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n)
    (hreg_lc : IsLocallyConstant reg)
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x j, (reg x).sideCard j = q * D₁ ∨ (reg x).sideCard j = q * D₁ + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    (M_tilde : Set (addFreePart Bool (Fin n → ℤ)))
    (hM_clopen : IsClopen M_tilde)
    (hM_sep : ∀ x ∈ M_tilde, ∀ y ∈ M_tilde, x ≠ y → SameOrbit x y → (d₀ : ℕ∞) ≤ orbitDist x y)
    (hM_cov : ∀ (i : Fin n) (j : Fin (m i)) (z : addFreePart Bool (Fin n → ℤ)),
      ∃ g ∈ (refineRegionMap D₁ q reg z).toSet,
        (∃ c : ℤ, g = c • (α i j • stdBasisVec n i)) ∧ freeShift g z ∈ M_tilde) :
    ∃ M : Set (addFreePart Bool (Fin n → ℤ)),
      IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℕ∞) ≤ orbitDist x y) ∧
      (∀ k : Fin m₀, ∀ x : addFreePart Bool (Fin n → ℤ),
        (∃ a ≤ 4 * (q * D₁) + 2, freeShift ((a : ℤ) • vs k) x ∈ M) ∧
        (∃ b ≤ 4 * (q * D₁) + 2, freeShift (-(b : ℤ) • vs k) x ∈ M)) ∧
      (∀ (i : Fin n) (j : Fin (m i)) (x : addFreePart Bool (Fin n → ℤ)),
        (∃ a ≤ 4 * (q * D₁) + 2, freeShift ((a : ℤ) • (α i j • stdBasisVec n i)) x ∈ M) ∧
        (∃ b ≤ 4 * (q * D₁) + 2, freeShift (-(b : ℤ) • (α i j • stdBasisVec n i)) x ∈ M)) :=
  ⟨_, clopen_strongMarker_union_spec hn hd₀ hD₁ hq hΔ_even vs hvs hΔ_big m α hα hα_le
    reg hreg_lc hzero hside hshift M_tilde hM_clopen hM_sep hM_cov⟩

/-- Concrete non-vacuity witness for `Arxiv250200598.slantedMarkerSet`: on $F(2^{\mathbb{Z}^2})$
with $d_0 = 2$, $D_1 = 3$, and the slanted generator $v = (1, 2)$, there exist $q \ge 1$, a locally
constant shift-equivariant region map `reg`, and a clopen nonempty, co-nonempty, $2$-separated
marker set $M \subseteq C_6$ covering $v$ positively and negatively within $4 (3 q) + 2$ steps. -/
theorem exists_witness_slantedMarker :
    let v : Fin 2 → ℤ := fun j ↦ if j.val = 0 then 1 else 2
    ∃ (q : ℕ) (reg : addFreePart Bool (Fin 2 → ℤ) → GenIntRect 2)
      (M : Set (addFreePart Bool (Fin 2 → ℤ))),
      1 ≤ q ∧ Even (q * 3) ∧ IsLocallyConstant reg ∧
      IsClopen M ∧ M.Nonempty ∧ Mᶜ.Nonempty ∧
      M ⊆ deltaCoreSet reg 6 ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (2 : ℕ∞) ≤ orbitDist x y) ∧
      (∀ x : addFreePart Bool (Fin 2 → ℤ),
        (∃ a ≤ 4 * (q * 3) + 2, freeShift ((a : ℤ) • v) x ∈ M) ∧
        (∃ b ≤ 4 * (q * 3) + 2, freeShift (-(b : ℤ) • v) x ∈ M)) := by
  let v : Fin 2 → ℤ := fun j ↦ if j.val = 0 then 1 else 2
  let vs : Fin 1 → (Fin 2 → ℤ) := fun _ ↦ v
  have hvs : ∀ k j, vs k j ≠ 0 := fun _ ⟨j, hj⟩ ↦ by dsimp only [vs, v]; split_ifs <;> omega
  have hv_norm : intVecSupNorm v = 2 := by
    refine le_antisymm ((intVecSupNorm_le_iff v 2).mpr fun ⟨j, hj⟩ ↦ ?_) ?_
    · dsimp only [v]; split_ifs <;> omega
    · simpa [v] using natAbs_le_intVecSupNorm v 1
  let μ₁ := slantedMuSeq 2 3 vs 1
  let q : ℕ := 2 * (16 * (μ₁ + 1) + 1)
  have hq : 1 ≤ q := by dsimp only [q]; omega
  have hΔ_even : Even (q * 3) := ⟨(16 * (μ₁ + 1) + 1) * 3, by dsimp only [q]; ring⟩
  have hΔ_big : ∀ k : Fin 1,
      2 ^ (2 + 1) * (slantedMuSeq 2 3 vs (k.val + 1) + 1) * intVecSupNorm (vs k) < q * 3 := by
    intro k; fin_cases k
    change 2 ^ 3 * (μ₁ + 1) * intVecSupNorm v < q * 3
    rw [hv_norm]; dsimp only [q]; omega
  obtain ⟨reg, hlc, hside, hzero, hshift, _, _, _⟩ :=
    exists_clopen_rect_region_map_bool_intVec 2 (q * 3) (by omega)
  let M := slantedMarkerSet (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) 3 vs hvs reg
  have := nontrivial_addFreePart_bool_intVec 2
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin 2 → ℤ)))
  have hcov := fun x ↦ exists_shift_mem_slantedMarkerSet (D₁ := 3) (by decide) (by decide)
    hΔ_even vs hvs hΔ_big hzero hside hshift 0 x
  obtain ⟨⟨a₀, _, ha₀⟩, _⟩ := hcov x₀
  have hside_ge : ∀ x j, q * 3 ≤ (reg x).sideCard j := fun x j ↦ by
    rcases hside x j with h | h <;> omega
  obtain ⟨c₀, _, _, hc₀_core⟩ := lem_hit (by decide : 1 ≤ 2) hΔ_even reg hzero hside_ge hshift
    v (hvs 0) (by simpa [vs] using hΔ_big 0) x₀
  have hnot_mem : freeShift (c₀ • v) x₀ ∉ M := by
    intro hm
    obtain ⟨k, hkm⟩ := mem_slantedMarkerSet_iff.mp hm
    fin_cases k
    exact (slantedLayerSet_subset_deltaCoreSet_sdiff (by decide) (by decide) 3 vs hvs reg 0 hkm).2
      hc₀_core
  exact ⟨q, reg, M, hq, hΔ_even, hlc,
    isClopen_slantedMarkerSet (by decide) (by decide) 3 vs hvs hlc,
    ⟨_, ha₀⟩, ⟨_, hnot_mem⟩,
    slantedMarkerSet_subset_deltaCoreSet (by decide) (by decide) 3 vs hvs reg,
    isOrbitSeparated_slantedMarkerSet (by decide) (by decide) (by decide) vs hvs hshift,
    hcov⟩

/-- Concrete non-vacuity witness for `Arxiv250200598.exists_clopen_strongMarker_of_refined_axial`:
on $F(2^{\mathbb{Z}^2})$ with $d_0 = 1$, $D_1 = 2$, slanted generator $v = (1, 1)$, and axial
generators $2 \mathbf{e}_0$ and $\mathbf{e}_1$, all hypotheses of the combined assembly theorem are
jointly satisfied and yield a clopen nonempty, co-nonempty strong marker set $M$ covering all three
generators positively and negatively within $4 (2 q) + 2$ steps. -/
theorem exists_witness_strongMarker_of_refined_axial :
    let v : Fin 2 → ℤ := fun _ ↦ 1
    let m : Fin 2 → ℕ := ![1, 1]
    let α : (i : Fin 2) → Fin (m i) → ℤ :=
      fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => ![2] | 1, _ => ![1]
    ∃ (q : ℕ) (reg : addFreePart Bool (Fin 2 → ℤ) → GenIntRect 2)
      (M : Set (addFreePart Bool (Fin 2 → ℤ))),
      1 ≤ q ∧ Even (q * 2) ∧ IsLocallyConstant reg ∧
      IsClopen M ∧ M.Nonempty ∧ Mᶜ.Nonempty ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (1 : ℕ∞) ≤ orbitDist x y) ∧
      (∀ x : addFreePart Bool (Fin 2 → ℤ),
        (∃ a ≤ 4 * (q * 2) + 2, freeShift ((a : ℤ) • v) x ∈ M) ∧
        (∃ b ≤ 4 * (q * 2) + 2, freeShift (-(b : ℤ) • v) x ∈ M)) ∧
      (∀ (i : Fin 2) (j : Fin (m i)) (x : addFreePart Bool (Fin 2 → ℤ)),
        (∃ a ≤ 4 * (q * 2) + 2, freeShift ((a : ℤ) • (α i j • stdBasisVec 2 i)) x ∈ M) ∧
        (∃ b ≤ 4 * (q * 2) + 2, freeShift (-(b : ℤ) • (α i j • stdBasisVec 2 i)) x ∈ M)) := by
  let v : Fin 2 → ℤ := fun _ ↦ 1
  let vs : Fin 1 → (Fin 2 → ℤ) := fun _ ↦ v
  have hvs : ∀ k j, vs k j ≠ 0 := fun _ _ ↦ by simp [vs, v]
  let m : Fin 2 → ℕ := ![1, 1]
  let α : (i : Fin 2) → Fin (m i) → ℤ :=
    fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => ![2] | 1, _ => ![1]
  have hα : ∀ (i : Fin 2) (j : Fin (m i)), α i j ≠ 0 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, hi, j, hj with
    | 0, _, 0, _ => exact show (2 : ℤ) ≠ 0 by omega
    | 1, _, 0, _ => exact show (1 : ℤ) ≠ 0 by omega
  have hα_le : ∀ (i : Fin 2) (j : Fin (m i)), (α i j).natAbs ≤ 2 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, hi, j, hj with
    | 0, _, 0, _ => exact show (2 : ℤ).natAbs ≤ 2 by omega
    | 1, _, 0, _ => exact show (1 : ℤ).natAbs ≤ 2 by omega
  have hv_norm : intVecSupNorm v = 1 :=
    le_antisymm ((intVecSupNorm_le_iff v 1).mpr fun _ ↦ by simp [v])
      (by simpa [v] using natAbs_le_intVecSupNorm v 0)
  let μ₁ := slantedMuSeq 1 2 vs 1
  let q : ℕ := 4 * (μ₁ + 1) + 1
  have hq : 1 ≤ q := by dsimp only [q]; omega
  have hΔ_even : Even (q * 2) := ⟨q, by ring⟩
  have hΔ_big : ∀ k : Fin 1,
      2 ^ (2 + 1) * (slantedMuSeq 1 2 vs (k.val + 1) + 1) * intVecSupNorm (vs k) < q * 2 := by
    intro k; fin_cases k
    change 2 ^ 3 * (μ₁ + 1) * intVecSupNorm v < q * 2
    rw [hv_norm]; dsimp only [q]; omega
  obtain ⟨reg, hlc, hside, hzero, hshift, _, _, _⟩ :=
    exists_clopen_rect_region_map_bool_intVec 2 (q * 2) (by omega)
  let M_tilde : Set (addFreePart Bool (Fin 2 → ℤ)) := Set.univ
  have hM_tilde_sep : ∀ x ∈ M_tilde, ∀ y ∈ M_tilde, x ≠ y → SameOrbit x y →
      (1 : ℕ∞) ≤ orbitDist x y := by
    intro x _ y _ hne horb
    obtain ⟨g, rfl⟩ := horb
    rw [orbitDist_freeShift_eq]
    have hg0 : g ≠ 0 := fun h ↦ hne (by rw [h, freeShift_zero])
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hg0
    have h1 : 1 ≤ intVecSupNorm g :=
      (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hj)).trans (natAbs_le_intVecSupNorm g j)
    exact_mod_cast h1
  have hM_cov : ∀ (i : Fin 2) (j : Fin (m i)) (z : addFreePart Bool (Fin 2 → ℤ)),
      ∃ g ∈ (refineRegionMap 2 q reg z).toSet,
        (∃ c : ℤ, g = c • (α i j • stdBasisVec 2 i)) ∧ freeShift g z ∈ M_tilde :=
    fun i j z ↦ ⟨0, zero_mem_refineRegionMap (by decide) hq hzero hside z,
      ⟨0, by simp⟩, Set.mem_univ _⟩
  obtain ⟨hM_clopen, hM_sep, hcov_slanted, hcov_axial⟩ :=
    clopen_strongMarker_union_spec (n := 2) (d₀ := 1) (D₁ := 2) (q := q) (m₀ := 1)
      (by decide) (by decide) (by decide) hq hΔ_even vs hvs hΔ_big m α hα hα_le
      reg hlc hzero hside hshift M_tilde isClopen_univ hM_tilde_sep hM_cov
  let M := (M_tilde ∩ upperFaceUnion 2 q reg) ∪
    slantedMarkerSet (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) 2 vs hvs reg
  have := nontrivial_addFreePart_bool_intVec 2
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin 2 → ℤ)))
  obtain ⟨⟨a₀, _, ha₀⟩, _⟩ := hcov_slanted 0 x₀
  have hside_ge : ∀ x j, q * 2 ≤ (reg x).sideCard j := fun x j ↦ by
    rcases hside x j with h | h <;> omega
  obtain ⟨c₀, _, _, hc₀_core⟩ := lem_hit (by decide : 1 ≤ 2) hΔ_even reg hzero hside_ge hshift
    v (hvs 0) (by simpa [vs] using hΔ_big 0) x₀
  have hnot_mem : freeShift (c₀ • v) x₀ ∉ M := by
    rintro (⟨_, hX⟩ | hms)
    · have h4 : freeShift (c₀ • v) x₀ ∈ deltaCoreSet reg (2 * 2) :=
        deltaCoreSet_anti reg (two_mul_le_slantedMuSeq 1 2 vs 1) hc₀_core
      have hdist := orbitDist_ge_of_upperFaceUnion_of_deltaCoreSet (d₀ := 1) (by decide) hq
        hzero hside hshift hX h4 (SameOrbit.refl _) (by decide)
      rw [orbitDist_self] at hdist
      exact absurd hdist (by decide)
    · obtain ⟨k, hkm⟩ := mem_slantedMarkerSet_iff.mp hms
      fin_cases k
      exact (slantedLayerSet_subset_deltaCoreSet_sdiff (by decide) (by decide) 2 vs hvs reg 0 hkm).2
        hc₀_core
  exact ⟨q, reg, M, hq, hΔ_even, hlc, hM_clopen, ⟨_, ha₀⟩, ⟨_, hnot_mem⟩, hM_sep,
    hcov_slanted 0, hcov_axial⟩

end CombinedAssemblyAndWitnesses

end Papers.arxiv_2502_00598
