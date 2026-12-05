module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.FractalDomain
public import PaperLib.LinearAlgebra.QuantumInformation.PauliExponential
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Positivity

/-!
# Real-Space Lattice Hamiltonians, Edge Occupation Ratio, and Spectral Symmetries

This module formalizes the boundary localization diagnostic $\rho_{\mathrm{Edge}}[\Psi]$ (both
aggregate and layer-resolved), real-space tight-binding Hamiltonians under open boundary
conditions (OBC) and double periodic boundary conditions (PBC) on canonical Pauli-matrix carriers,
continuous-time Schr\"{o}dinger evolution, inter-layer decoupling at $\nu = 0$ and $\mu = 0$, and
QSH-swap intertwining symmetry on arbitrary finite planar and fractal lattice domains under
standard Lean axioms.

## Main declarations

1. **Edge occupation ratio $\rho_{\mathrm{Edge}}[\Psi]$ (aggregate and layer-resolved)**:
   - `edgeOccupationRatio`, `edgeOccupationRatio_def`, `edgeOccupationRatio_uniform`,
     `edgeOccupationRatio_pure_edge`, `edgeOccupationRatio_pure_bulk`,
     `edgeOccupationRatio_le_one`, `neg_ratio_le_edgeOccupationRatio`,
     `edgeOccupationRatio_pos_iff`, `edgeOccupationRatio_smul`.
   - `chernLayerIndex`, `chernLayerSlice`, `layerEdgeOccupationRatio`,
     `sum_chernLayerSlice_norm_sq`.
2. **Real-space tight-binding Hamiltonians (OBC and double PBC) & decoupling**:
   - `chernOnsiteBlock`, `chernHopPlusX`, `chernHopMinusX`, `chernHopPlusY`, `chernHopMinusY`,
     `chernRealSpaceOBC`, `qshBilayerHam`, `qshRealSpaceOBC`, `stackedQshHam`,
     `stackedQshRealSpaceOBC`, `chernRealSpacePBC`, `qshRealSpacePBC`, `stackedQshRealSpacePBC`.
   - `stackedQshHam_zero_offDiag`, `qshBilayerHam_zero_offDiag`,
     `stackedQshRealSpaceOBC_nu_zero_offDiag`, `stackedQshRealSpaceOBC_mu_zero_sameCopy_offDiag`.
3. **Time evolution, Hermitian unitarity, and QSH-swap intertwining symmetry**:
   - `timeEvolution`, `timeEvolution_zero`, `isHermitian_chernRealSpaceOBC_zero`,
     `isHermitian_qshRealSpaceOBC_zero`, `isHermitian_stackedQshRealSpaceOBC_zero`,
     `exp_neg_I_smul_mem_unitaryGroup_of_isHermitian`,
     `sum_norm_sq_timeEvolution_of_isHermitian`.
   - `realSpaceSwapMetric`, `stackedQshRealSpaceOBC_swap_conjTranspose`,
     `stackedQshRealSpaceOBC_charpoly_map_conj`, `stackedQshRealSpaceOBC_charpoly_coeff_im`,
     `stackedQshRealSpaceOBC_eigenvalue_conj_iff`.

## Source correspondence

* `arxiv_v3.tex`:
  * Eq. (1) (lines 169–176): `chernRealSpaceOBC`, `qshRealSpaceOBC`.
  * Eq. (2) (lines 185–190) & Fig. 2(a2): `edgeOccupationRatio`, `chernLayerSlice`,
    `layerEdgeOccupationRatio`, and extremal, uniform, positivity, and scaling laws.
  * Eq. (3) (lines 194–201) & Fig. 2(b, c): `stackedQshRealSpaceOBC`, `stackedQshRealSpacePBC`,
    decoupling when $\nu = 0$ or $\mu = 0$, `realSpaceSwapMetric`,
    `stackedQshRealSpaceOBC_swap_conjTranspose`.
  * Fig. 2 & Fig. 5: `timeEvolution` and probability conservation in the Hermitian limit
    ($\gamma = 0$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped ComplexOrder Matrix

/-! ### Section 1: Edge Occupation Ratio $\rho_{\mathrm{Edge}}[\Psi]$ -/

section EdgeOccupationRatio

/-- Edge occupation ratio $\rho_{\mathrm{Edge}}[\Psi]$ of a lattice wavefunction
$\Psi : S \to V$, comparing boundary weight against bulk weight weighted by the
boundary-to-bulk site count ratio $A_{\mathrm{Edge}} / A_{\mathrm{Bulk}}$. -/
noncomputable def edgeOccupationRatio {V : Type*} [SeminormedAddCommGroup V]
    (S : Finset (ℤ × ℤ)) (Ψ : S → V) : ℝ :=
  ((∑ r : S with r.1 ∈ edgeSites S, ‖Ψ r‖ ^ 2) -
    ((edgeSites S).card : ℝ) / (bulkSites S).card *
      (∑ r : S with r.1 ∈ bulkSites S, ‖Ψ r‖ ^ 2)) /
    (∑ r : S, ‖Ψ r‖ ^ 2)

/-- Definitional expansion of `edgeOccupationRatio`. -/
theorem edgeOccupationRatio_def {V : Type*} [SeminormedAddCommGroup V]
    (S : Finset (ℤ × ℤ)) (Ψ : S → V) :
    edgeOccupationRatio S Ψ =
      ((∑ r : S with r.1 ∈ edgeSites S, ‖Ψ r‖ ^ 2) -
        ((edgeSites S).card : ℝ) / (bulkSites S).card *
          (∑ r : S with r.1 ∈ bulkSites S, ‖Ψ r‖ ^ 2)) /
        (∑ r : S, ‖Ψ r‖ ^ 2) := by
  rfl

private lemma card_subtype_filter_edgeSites (S : Finset (ℤ × ℤ)) :
    (Finset.univ.filter (fun r : S ↦ r.1 ∈ edgeSites S)).card = (edgeSites S).card := by
  have himg : (Finset.univ.filter (fun r : S ↦ r.1 ∈ edgeSites S)).image Subtype.val =
      edgeSites S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨a, _, haE, hax⟩ ↦ hax ▸ haE, fun hx ↦ ⟨x, edgeSites_subset S hx, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective (Finset.univ.filter fun r : S ↦ r.1 ∈ edgeSites S)
    Subtype.val_injective, himg]

private lemma card_subtype_filter_bulkSites (S : Finset (ℤ × ℤ)) :
    (Finset.univ.filter (fun r : S ↦ r.1 ∈ bulkSites S)).card = (bulkSites S).card := by
  have himg : (Finset.univ.filter (fun r : S ↦ r.1 ∈ bulkSites S)).image Subtype.val =
      bulkSites S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨a, _, haB, hax⟩ ↦ hax ▸ haB, fun hx ↦ ⟨x, bulkSites_subset S hx, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective (Finset.univ.filter fun r : S ↦ r.1 ∈ bulkSites S)
    Subtype.val_injective, himg]

/-- Partition of total squared site norm into boundary and bulk contributions:
$\sum_{\mathbf{r} \in \mathrm{Edge}} \|\Psi(\mathbf{r})\|^2 +
 \sum_{\mathbf{r} \in \mathrm{Bulk}} \|\Psi(\mathbf{r})\|^2 =
 \sum_{\mathbf{r} \in S} \|\Psi(\mathbf{r})\|^2$. -/
theorem sum_edge_add_sum_bulk {V : Type*} [SeminormedAddCommGroup V]
    (S : Finset (ℤ × ℤ)) (Ψ : S → V) :
    (∑ r : S with r.1 ∈ edgeSites S, ‖Ψ r‖ ^ 2) +
      (∑ r : S with r.1 ∈ bulkSites S, ‖Ψ r‖ ^ 2) = ∑ r : S, ‖Ψ r‖ ^ 2 := by
  have hbulk_eq : (Finset.univ.filter (fun r : S ↦ r.1 ∈ bulkSites S)) =
      Finset.univ.filter (fun r : S ↦ r.1 ∉ edgeSites S) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bulkSites_def, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨r.2, h⟩⟩
  rw [hbulk_eq]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : S ↦ r.1 ∈ edgeSites S)
    (fun r : S ↦ ‖Ψ r‖ ^ 2)

private lemma total_weight_pos {V : Type*} [NormedAddCommGroup V]
    {S : Finset (ℤ × ℤ)} {Ψ : S → V} (hNe : ∃ r : S, Ψ r ≠ 0) :
    0 < ∑ r : S, ‖Ψ r‖ ^ 2 := by
  obtain ⟨r₀, hr₀⟩ := hNe
  have hr₀_pos : 0 < ‖Ψ r₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr₀)
  exact Finset.sum_pos' (fun r _ ↦ sq_nonneg (‖Ψ r‖)) ⟨r₀, Finset.mem_univ r₀, hr₀_pos⟩

/-- For any spatially uniform nonzero state ($\|\Psi(\mathbf{r})\| = c \neq 0$ on $S$), the edge
occupation ratio vanishes identically: $\rho_{\mathrm{Edge}}[\Psi] = 0$. -/
theorem edgeOccupationRatio_uniform {V : Type*} [SeminormedAddCommGroup V]
    {S : Finset (ℤ × ℤ)} {Ψ : S → V} {c : ℝ}
    (hBulk : 0 < (bulkSites S).card) (hUnif : ∀ r : S, ‖Ψ r‖ = c) (hc : c ≠ 0) :
    edgeOccupationRatio S Ψ = 0 := by
  rw [edgeOccupationRatio_def]
  have hfn : (fun r : S ↦ ‖Ψ r‖ ^ 2) = fun _ ↦ c ^ 2 := funext fun r ↦ by rw [hUnif r]
  have hsumE : (∑ r : S with r.1 ∈ edgeSites S, ‖Ψ r‖ ^ 2) = (edgeSites S).card * c ^ 2 := by
    rw [hfn, Finset.sum_const, nsmul_eq_mul, card_subtype_filter_edgeSites]
  have hsumB : (∑ r : S with r.1 ∈ bulkSites S, ‖Ψ r‖ ^ 2) = (bulkSites S).card * c ^ 2 := by
    rw [hfn, Finset.sum_const, nsmul_eq_mul, card_subtype_filter_bulkSites]
  have hB_ne : ((bulkSites S).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htot_pos : 0 < ∑ r : S, ‖Ψ r‖ ^ 2 := by
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp hBulk
    have hr₀_mem : r₀ ∈ S := bulkSites_subset S hr₀
    refine Finset.sum_pos' (fun r _ ↦ sq_nonneg _) ⟨⟨r₀, hr₀_mem⟩, Finset.mem_univ _, ?_⟩
    rw [hUnif ⟨r₀, hr₀_mem⟩]
    exact sq_pos_of_ne_zero hc
  rw [div_eq_iff (ne_of_gt htot_pos), zero_mul, hsumE, hsumB]
  field_simp [hB_ne]
  ring

/-- For a state completely localized on the boundary ($\Psi(\mathbf{r}) = 0$ on `bulkSites S`)
with nonzero norm on a domain with nonempty bulk, the edge occupation ratio equals $1$. -/
theorem edgeOccupationRatio_pure_edge {V : Type*} [NormedAddCommGroup V]
    {S : Finset (ℤ × ℤ)} {Ψ : S → V}
    (hBulk : 0 < (bulkSites S).card)
    (hZero : ∀ r : S, r.1 ∈ bulkSites S → Ψ r = 0)
    (hNe : ∃ r : S, Ψ r ≠ 0) :
    edgeOccupationRatio S Ψ = 1 := by
  rw [edgeOccupationRatio_def]
  have hB_ne : ((bulkSites S).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBulk.ne'
  have hB0 : (∑ r : S with r.1 ∈ bulkSites S, ‖Ψ r‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_filter] at hr
    rw [hZero r hr.2, norm_zero, sq, mul_zero]
  have htot := sum_edge_add_sum_bulk S Ψ
  rw [hB0, add_zero] at htot
  have htot_ne : (∑ r : S, ‖Ψ r‖ ^ 2) ≠ 0 := ne_of_gt (total_weight_pos hNe)
  rw [div_eq_iff htot_ne, one_mul, ← htot]
  apply mul_left_cancel₀ hB_ne
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hB_ne, hB0, mul_zero, sub_zero]

/-- For a state completely supported in the bulk ($\Psi(\mathbf{r}) = 0$ on `edgeSites S`) with
nonzero norm, the edge occupation ratio equals $-A_{\mathrm{Edge}} / A_{\mathrm{Bulk}}$. -/
theorem edgeOccupationRatio_pure_bulk {V : Type*} [NormedAddCommGroup V]
    {S : Finset (ℤ × ℤ)} {Ψ : S → V}
    (hZero : ∀ r : S, r.1 ∈ edgeSites S → Ψ r = 0)
    (hNe : ∃ r : S, Ψ r ≠ 0) :
    edgeOccupationRatio S Ψ = -((edgeSites S).card : ℝ) / (bulkSites S).card := by
  rw [edgeOccupationRatio_def]
  have hE0 : (∑ r : S with r.1 ∈ edgeSites S, ‖Ψ r‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_filter] at hr
    rw [hZero r hr.2, norm_zero, sq, mul_zero]
  have htot := sum_edge_add_sum_bulk S Ψ
  rw [hE0, zero_add] at htot
  have htot_ne : (∑ r : S, ‖Ψ r‖ ^ 2) ≠ 0 := ne_of_gt (total_weight_pos hNe)
  rw [hE0, htot, zero_sub, ← neg_mul, mul_div_cancel_right₀ _ htot_ne, neg_div]

/-- Upper bound $\rho_{\mathrm{Edge}}[\Psi] \le 1$ for any nonzero state when `bulkSites S` is
nonempty. -/
theorem edgeOccupationRatio_le_one {V : Type*} [NormedAddCommGroup V]
    {S : Finset (ℤ × ℤ)} {Ψ : S → V}
    (hBulk : 0 < (bulkSites S).card) (hNe : ∃ r : S, Ψ r ≠ 0) :
    edgeOccupationRatio S Ψ ≤ 1 := by
  rw [edgeOccupationRatio_def]
  have htot := sum_edge_add_sum_bulk S Ψ
  have htot_pos : 0 < ∑ r : S, ‖Ψ r‖ ^ 2 := total_weight_pos hNe
  have hB_nonneg : 0 ≤ ∑ r : S with r.1 ∈ bulkSites S, ‖Ψ r‖ ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  have hratio_nonneg : 0 ≤ ((edgeSites S).card : ℝ) / (bulkSites S).card := by positivity
  rw [div_le_one htot_pos, ← htot]
  nlinarith

/-- Lower bound $-A_{\mathrm{Edge}} / A_{\mathrm{Bulk}} \le \rho_{\mathrm{Edge}}[\Psi]$ for any
nonzero state when `bulkSites S` is nonempty. -/
theorem neg_ratio_le_edgeOccupationRatio {V : Type*} [NormedAddCommGroup V]
    {S : Finset (ℤ × ℤ)} {Ψ : S → V}
    (hBulk : 0 < (bulkSites S).card) (hNe : ∃ r : S, Ψ r ≠ 0) :
    -((edgeSites S).card : ℝ) / (bulkSites S).card ≤ edgeOccupationRatio S Ψ := by
  rw [edgeOccupationRatio_def]
  have htot := sum_edge_add_sum_bulk S Ψ
  have htot_pos : 0 < ∑ r : S, ‖Ψ r‖ ^ 2 := total_weight_pos hNe
  have hE_nonneg : 0 ≤ ∑ r : S with r.1 ∈ edgeSites S, ‖Ψ r‖ ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  have hratio_nonneg : 0 ≤ ((edgeSites S).card : ℝ) / (bulkSites S).card := by positivity
  rw [le_div_iff₀ htot_pos, ← htot, neg_div]
  nlinarith

/-- Positivity criterion: $\rho_{\mathrm{Edge}}[\Psi] > 0$ if and only if the average squared
norm on boundary sites strictly exceeds the average squared norm on bulk sites. -/
theorem edgeOccupationRatio_pos_iff {V : Type*} [NormedAddCommGroup V]
    {S : Finset (ℤ × ℤ)} {Ψ : S → V}
    (hEdge : 0 < (edgeSites S).card) (hBulk : 0 < (bulkSites S).card)
    (hNe : ∃ r : S, Ψ r ≠ 0) :
    0 < edgeOccupationRatio S Ψ ↔
      (∑ r : S with r.1 ∈ bulkSites S, ‖Ψ r‖ ^ 2) / (bulkSites S).card <
        (∑ r : S with r.1 ∈ edgeSites S, ‖Ψ r‖ ^ 2) / (edgeSites S).card := by
  rw [edgeOccupationRatio_def, div_pos_iff_of_pos_right (total_weight_pos hNe)]
  have hE_pos : (0 : ℝ) < (edgeSites S).card := Nat.cast_pos.mpr hEdge
  have hB_pos : (0 : ℝ) < (bulkSites S).card := Nat.cast_pos.mpr hBulk
  rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hB_pos, div_lt_div_iff₀ hB_pos hE_pos]
  constructor <;> intro h <;> linarith

/-- Scale invariance of `edgeOccupationRatio` under nonzero complex scalar multiplication. -/
theorem edgeOccupationRatio_smul {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (S : Finset (ℤ × ℤ)) (Ψ : S → V) {c : ℂ} (hc : c ≠ 0) :
    edgeOccupationRatio S (c • Ψ) = edgeOccupationRatio S Ψ := by
  simp only [edgeOccupationRatio_def, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [mul_left_comm (((edgeSites S).card : ℝ) / (bulkSites S).card), ← mul_sub,
    mul_div_mul_left _ _ hc2]

/-- Orbital embedding `(l, s) ↦ 2 * l + s` mapping Chern layer `l : Fin 4` and sublattice spin
`s : Fin 2` into the 8-component stacked-QSH fiber `Fin 8`. -/
@[expose] def chernLayerIndex (l : Fin 4) (s : Fin 2) : Fin 8 :=
  ⟨2 * l.val + s.val, by omega⟩

/-- Layer-resolved spinor slice $\Psi_l : S \to \mathbb{C}^2$ (equipped with the Euclidean $L^2$
norm) of an 8-component stacked-QSH lattice state $\psi : S \times \mathrm{Fin}\,8 \to \mathbb{C}$
on Chern layer $l \in \mathrm{Fin}\,4$ (Fig. 2(a2)). -/
noncomputable def chernLayerSlice (S : Finset (ℤ × ℤ)) (l : Fin 4)
    (ψ : S × Fin 8 → ℂ) (r : S) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun s : Fin 2 ↦ ψ (r, chernLayerIndex l s)

/-- Entrywise evaluation of `chernLayerSlice`. -/
@[simp]
theorem chernLayerSlice_apply (S : Finset (ℤ × ℤ)) (l : Fin 4)
    (ψ : S × Fin 8 → ℂ) (r : S) (s : Fin 2) :
    (chernLayerSlice S l ψ r).ofLp s = ψ (r, chernLayerIndex l s) := by
  rfl

/-- Layer-resolved edge occupation ratio $\rho_{\mathrm{Edge}}^{(l)}[\psi]$ on Chern layer
$l \in \mathrm{Fin}\,4$ (Fig. 2(a2)). -/
noncomputable def layerEdgeOccupationRatio (S : Finset (ℤ × ℤ)) (l : Fin 4)
    (ψ : S × Fin 8 → ℂ) : ℝ :=
  edgeOccupationRatio S (chernLayerSlice S l ψ)

/-- Definitional expansion of `layerEdgeOccupationRatio`. -/
theorem layerEdgeOccupationRatio_def (S : Finset (ℤ × ℤ)) (l : Fin 4)
    (ψ : S × Fin 8 → ℂ) :
    layerEdgeOccupationRatio S l ψ = edgeOccupationRatio S (chernLayerSlice S l ψ) := by
  rfl

/-- At every lattice site $r \in S$, the squared $L^2$ norms of the four Chern-layer slices sum
to the full 8-component site weight $\sum_{a \in \mathrm{Fin}\,8} |\psi(r, a)|^2$. -/
theorem sum_chernLayerSlice_norm_sq (S : Finset (ℤ × ℤ)) (ψ : S × Fin 8 → ℂ) (r : S) :
    ∑ l : Fin 4, ‖chernLayerSlice S l ψ r‖ ^ 2 = ∑ a : Fin 8, ‖ψ (r, a)‖ ^ 2 := by
  have hslice : ∀ l : Fin 4,
      ‖chernLayerSlice S l ψ r‖ ^ 2 = ∑ s : Fin 2, ‖ψ (r, chernLayerIndex l s)‖ ^ 2 := by
    intro l
    rw [chernLayerSlice, EuclideanSpace.norm_sq_eq]
  simp_rw [hslice, Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_eight]
  abel

end EdgeOccupationRatio

/-! ### Section 2: Real-Space Tight-Binding Chern, QSH, and Stacked-QSH Hamiltonians -/

section TightBindingHamiltonians

/-- Onsite $2 \times 2$ Chern block $m\sigma_x + i\gamma\sigma_y = P(m, i\gamma, 0)$ in
$\mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
noncomputable def chernOnsiteBlock (m γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliVecMat (m : ℂ) (Complex.I * γ) 0

/-- Definitional expansion of `chernOnsiteBlock` via `QuantumInformation.pauliVecMat`. -/
theorem chernOnsiteBlock_def (m γ : ℝ) :
    chernOnsiteBlock m γ = QuantumInformation.pauliVecMat (m : ℂ) (Complex.I * γ) 0 := by
  rfl

/-- Entry $(0, 0)$ of `chernOnsiteBlock m γ` vanishes. -/
@[simp, grind =]
theorem chernOnsiteBlock_apply_zero_zero (m γ : ℝ) : chernOnsiteBlock m γ 0 0 = 0 := by
  simp [chernOnsiteBlock_def]

/-- Entry $(0, 1)$ of `chernOnsiteBlock m γ` equals $m + \gamma$. -/
@[simp, grind =]
theorem chernOnsiteBlock_apply_zero_one (m γ : ℝ) :
    chernOnsiteBlock m γ 0 1 = (m : ℂ) + γ := by
  rw [chernOnsiteBlock_def, QuantumInformation.pauliVecMat_apply_zero_one]
  calc
    (m : ℂ) - Complex.I * (Complex.I * γ) = (m : ℂ) - (Complex.I * Complex.I) * γ := by ring
    _ = (m : ℂ) + γ := by rw [Complex.I_mul_I]; ring

/-- Entry $(1, 0)$ of `chernOnsiteBlock m γ` equals $m - \gamma$. -/
@[simp, grind =]
theorem chernOnsiteBlock_apply_one_zero (m γ : ℝ) :
    chernOnsiteBlock m γ 1 0 = (m : ℂ) - γ := by
  rw [chernOnsiteBlock_def, QuantumInformation.pauliVecMat_apply_one_zero]
  calc
    (m : ℂ) + Complex.I * (Complex.I * γ) = (m : ℂ) + (Complex.I * Complex.I) * γ := by ring
    _ = (m : ℂ) - γ := by rw [Complex.I_mul_I]; ring

/-- Entry $(1, 1)$ of `chernOnsiteBlock m γ` vanishes. -/
@[simp, grind =]
theorem chernOnsiteBlock_apply_one_one (m γ : ℝ) : chernOnsiteBlock m γ 1 1 = 0 := by
  simp [chernOnsiteBlock_def]

/-- Nearest-neighbor $+x$ hopping matrix
$\frac{1}{2}(\sigma_x - i\sigma_y) = P(\frac{1}{2}, -\frac{i}{2}, 0)$. -/
noncomputable def chernHopPlusX : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliVecMat (1 / 2) (-Complex.I / 2) 0

/-- Definitional expansion of `chernHopPlusX`. -/
theorem chernHopPlusX_def :
    chernHopPlusX = QuantumInformation.pauliVecMat (1 / 2) (-Complex.I / 2) 0 := by
  rfl

@[simp, grind =]
theorem chernHopPlusX_apply_zero_zero : chernHopPlusX 0 0 = 0 := by
  simp [chernHopPlusX_def]

@[simp, grind =]
theorem chernHopPlusX_apply_zero_one : chernHopPlusX 0 1 = 0 := by
  rw [chernHopPlusX_def, QuantumInformation.pauliVecMat_apply_zero_one]
  calc
    (1 / 2 : ℂ) - Complex.I * (-Complex.I / 2)
        = (1 + Complex.I * Complex.I) / 2 := by ring
    _ = 0 := by rw [Complex.I_mul_I]; ring

@[simp, grind =]
theorem chernHopPlusX_apply_one_zero : chernHopPlusX 1 0 = 1 := by
  rw [chernHopPlusX_def, QuantumInformation.pauliVecMat_apply_one_zero]
  calc
    (1 / 2 : ℂ) + Complex.I * (-Complex.I / 2)
        = (1 - Complex.I * Complex.I) / 2 := by ring
    _ = 1 := by rw [Complex.I_mul_I]; ring

@[simp, grind =]
theorem chernHopPlusX_apply_one_one : chernHopPlusX 1 1 = 0 := by
  simp [chernHopPlusX_def]

/-- Nearest-neighbor $-x$ hopping matrix
$\frac{1}{2}(\sigma_x + i\sigma_y) = P(\frac{1}{2}, \frac{i}{2}, 0)$. -/
noncomputable def chernHopMinusX : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliVecMat (1 / 2) (Complex.I / 2) 0

/-- Definitional expansion of `chernHopMinusX`. -/
theorem chernHopMinusX_def :
    chernHopMinusX = QuantumInformation.pauliVecMat (1 / 2) (Complex.I / 2) 0 := by
  rfl

@[simp, grind =]
theorem chernHopMinusX_apply_zero_zero : chernHopMinusX 0 0 = 0 := by
  simp [chernHopMinusX_def]

@[simp, grind =]
theorem chernHopMinusX_apply_zero_one : chernHopMinusX 0 1 = 1 := by
  rw [chernHopMinusX_def, QuantumInformation.pauliVecMat_apply_zero_one]
  calc
    (1 / 2 : ℂ) - Complex.I * (Complex.I / 2)
        = (1 - Complex.I * Complex.I) / 2 := by ring
    _ = 1 := by rw [Complex.I_mul_I]; ring

@[simp, grind =]
theorem chernHopMinusX_apply_one_zero : chernHopMinusX 1 0 = 0 := by
  rw [chernHopMinusX_def, QuantumInformation.pauliVecMat_apply_one_zero]
  calc
    (1 / 2 : ℂ) + Complex.I * (Complex.I / 2)
        = (1 + Complex.I * Complex.I) / 2 := by ring
    _ = 0 := by rw [Complex.I_mul_I]; ring

@[simp, grind =]
theorem chernHopMinusX_apply_one_one : chernHopMinusX 1 1 = 0 := by
  simp [chernHopMinusX_def]

/-- Nearest-neighbor $+y$ hopping matrix
$\frac{1}{2}(\sigma_x - i\sigma_z) = P(\frac{1}{2}, 0, -\frac{i}{2})$. -/
noncomputable def chernHopPlusY : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliVecMat (1 / 2) 0 (-Complex.I / 2)

/-- Definitional expansion of `chernHopPlusY`. -/
theorem chernHopPlusY_def :
    chernHopPlusY = QuantumInformation.pauliVecMat (1 / 2) 0 (-Complex.I / 2) := by
  rfl

@[simp, grind =]
theorem chernHopPlusY_apply_zero_zero : chernHopPlusY 0 0 = -Complex.I / 2 := by
  simp [chernHopPlusY_def]

@[simp, grind =]
theorem chernHopPlusY_apply_zero_one : chernHopPlusY 0 1 = 1 / 2 := by
  simp [chernHopPlusY_def]

@[simp, grind =]
theorem chernHopPlusY_apply_one_zero : chernHopPlusY 1 0 = 1 / 2 := by
  simp [chernHopPlusY_def]

@[simp, grind =]
theorem chernHopPlusY_apply_one_one : chernHopPlusY 1 1 = Complex.I / 2 := by
  rw [chernHopPlusY_def, QuantumInformation.pauliVecMat_apply_one_one]
  ring

/-- Nearest-neighbor $-y$ hopping matrix
$\frac{1}{2}(\sigma_x + i\sigma_z) = P(\frac{1}{2}, 0, \frac{i}{2})$. -/
noncomputable def chernHopMinusY : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliVecMat (1 / 2) 0 (Complex.I / 2)

/-- Definitional expansion of `chernHopMinusY`. -/
theorem chernHopMinusY_def :
    chernHopMinusY = QuantumInformation.pauliVecMat (1 / 2) 0 (Complex.I / 2) := by
  rfl

@[simp, grind =]
theorem chernHopMinusY_apply_zero_zero : chernHopMinusY 0 0 = Complex.I / 2 := by
  simp [chernHopMinusY_def]

@[simp, grind =]
theorem chernHopMinusY_apply_zero_one : chernHopMinusY 0 1 = 1 / 2 := by
  simp [chernHopMinusY_def]

@[simp, grind =]
theorem chernHopMinusY_apply_one_zero : chernHopMinusY 1 0 = 1 / 2 := by
  simp [chernHopMinusY_def]

@[simp, grind =]
theorem chernHopMinusY_apply_one_one : chernHopMinusY 1 1 = -Complex.I / 2 := by
  rw [chernHopMinusY_def, QuantumInformation.pauliVecMat_apply_one_one]
  ring

private lemma chernOnsiteBlock_conjTranspose (m γ : ℝ) :
    (chernOnsiteBlock m γ)ᴴ = chernOnsiteBlock m (-γ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, sub_eq_add_neg]

private lemma chernHopPlusX_conjTranspose : chernHopPlusXᴴ = chernHopMinusX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

private lemma chernHopMinusX_conjTranspose : chernHopMinusXᴴ = chernHopPlusX := by
  rw [← chernHopPlusX_conjTranspose, Matrix.conjTranspose_conjTranspose]

private lemma chernHopPlusY_conjTranspose : chernHopPlusYᴴ = chernHopMinusY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

private lemma chernHopMinusY_conjTranspose : chernHopMinusYᴴ = chernHopPlusY := by
  rw [← chernHopPlusY_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- Real-space open-boundary-condition (OBC) tight-binding Hamiltonian of a single non-Hermitian
Chern insulator layer on an arbitrary finite lattice domain $S \subset \mathbb{Z}^2$, with onsite
term $m\sigma_x + i\gamma\sigma_y$, $\pm x$ hoppings $\frac{1}{2}(\sigma_x \mp i\sigma_y)$, and
$\pm y$ hoppings $\frac{1}{2}(\sigma_x \mp i\sigma_z)$. -/
noncomputable def chernRealSpaceOBC (S : Finset (ℤ × ℤ)) (m γ : ℝ) :
    Matrix (S × Fin 2) (S × Fin 2) ℂ :=
  Matrix.of fun (r, s) (r', s') ↦
    (if r'.1 = r.1 then chernOnsiteBlock m γ s s' else 0) +
    (if r'.1 = (r.1.1 + 1, r.1.2) then chernHopPlusX s s' else 0) +
    (if r'.1 = (r.1.1 - 1, r.1.2) then chernHopMinusX s s' else 0) +
    (if r'.1 = (r.1.1, r.1.2 + 1) then chernHopPlusY s s' else 0) +
    (if r'.1 = (r.1.1, r.1.2 - 1) then chernHopMinusY s s' else 0)

/-- Entrywise expansion of `chernRealSpaceOBC`. -/
theorem chernRealSpaceOBC_apply (S : Finset (ℤ × ℤ)) (m γ : ℝ) (r r' : S) (s s' : Fin 2) :
    chernRealSpaceOBC S m γ (r, s) (r', s') =
      if r'.1 = r.1 then chernOnsiteBlock m γ s s'
      else if r'.1 = (r.1.1 + 1, r.1.2) then chernHopPlusX s s'
      else if r'.1 = (r.1.1 - 1, r.1.2) then chernHopMinusX s s'
      else if r'.1 = (r.1.1, r.1.2 + 1) then chernHopPlusY s s'
      else if r'.1 = (r.1.1, r.1.2 - 1) then chernHopMinusY s s'
      else 0 := by
  dsimp [chernRealSpaceOBC]
  rcases r with ⟨⟨x, y⟩, hr⟩
  rcases r' with ⟨⟨x', y'⟩, hr'⟩
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all <;> omega

private lemma conjTranspose_chernRealSpaceOBC (S : Finset (ℤ × ℤ)) (m γ : ℝ) :
    (chernRealSpaceOBC S m γ)ᴴ = chernRealSpaceOBC S m (-γ) := by
  ext ⟨r, s⟩ ⟨r', s'⟩
  simp only [Matrix.conjTranspose_apply, chernRealSpaceOBC, Matrix.of_apply, star_add]
  have h1 : (r.1 = r'.1) ↔ (r'.1 = r.1) := eq_comm
  have h2 : (r.1 = (r'.1.1 + 1, r'.1.2)) ↔ (r'.1 = (r.1.1 - 1, r.1.2)) := by
    simp only [Prod.ext_iff]; omega
  have h3 : (r.1 = (r'.1.1 - 1, r'.1.2)) ↔ (r'.1 = (r.1.1 + 1, r.1.2)) := by
    simp only [Prod.ext_iff]; omega
  have h4 : (r.1 = (r'.1.1, r'.1.2 + 1)) ↔ (r'.1 = (r.1.1, r.1.2 - 1)) := by
    simp only [Prod.ext_iff]; omega
  have h5 : (r.1 = (r'.1.1, r'.1.2 - 1)) ↔ (r'.1 = (r.1.1, r.1.2 + 1)) := by
    simp only [Prod.ext_iff]; omega
  have c0 : ∀ s₁ s₂ : Fin 2, star (chernOnsiteBlock m γ s₂ s₁) = chernOnsiteBlock m (-γ) s₁ s₂ :=
    fun s₁ s₂ ↦ by simpa using congrFun (congrFun (chernOnsiteBlock_conjTranspose m γ) s₁) s₂
  have cpx : ∀ s₁ s₂ : Fin 2, star (chernHopPlusX s₂ s₁) = chernHopMinusX s₁ s₂ :=
    fun s₁ s₂ ↦ by simpa using congrFun (congrFun chernHopPlusX_conjTranspose s₁) s₂
  have cmx : ∀ s₁ s₂ : Fin 2, star (chernHopMinusX s₂ s₁) = chernHopPlusX s₁ s₂ :=
    fun s₁ s₂ ↦ by simpa using congrFun (congrFun chernHopMinusX_conjTranspose s₁) s₂
  have cpy : ∀ s₁ s₂ : Fin 2, star (chernHopPlusY s₂ s₁) = chernHopMinusY s₁ s₂ :=
    fun s₁ s₂ ↦ by simpa using congrFun (congrFun chernHopPlusY_conjTranspose s₁) s₂
  have cmy : ∀ s₁ s₂ : Fin 2, star (chernHopMinusY s₂ s₁) = chernHopPlusY s₁ s₂ :=
    fun s₁ s₂ ↦ by simpa using congrFun (congrFun chernHopMinusY_conjTranspose s₁) s₂
  simp only [apply_ite (star : ℂ → ℂ), star_zero, h1, h2, h3, h4, h5, c0, cpx, cmx, cpy, cmy]
  abel

/-- Chern-layer index ($0$ or $1$) inside a 4-component QSH orbital index `a : Fin 4`. -/
@[expose] def qshLayerIdx (a : Fin 4) : Fin 2 := ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩

/-- Definitional expansion of `qshLayerIdx`. -/
theorem qshLayerIdx_def (a : Fin 4) :
    qshLayerIdx a = ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩ := by
  rfl

/-- Sublattice/spin index ($0$ or $1$) inside a 4-component QSH orbital index `a : Fin 4`. -/
@[expose] def qshSpinIdx (a : Fin 4) : Fin 2 := ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩

/-- Definitional expansion of `qshSpinIdx`. -/
theorem qshSpinIdx_def (a : Fin 4) :
    qshSpinIdx a = ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- Generic QSH bilayer assembly over site type `α`, combining two single-layer Hamiltonians
`H₁, H₂` with onsite parallel helical tunneling $\mu \mathbbm{1}_2$. -/
noncomputable def qshBilayerHam {α : Type*} [DecidableEq α]
    (H₁ H₂ : Matrix (α × Fin 2) (α × Fin 2) ℂ) (μ : ℝ) :
    Matrix (α × Fin 4) (α × Fin 4) ℂ :=
  Matrix.of fun (r, a) (r', b) ↦
    if qshLayerIdx a = 0 ∧ qshLayerIdx b = 0 then
      H₁ (r, qshSpinIdx a) (r', qshSpinIdx b)
    else if qshLayerIdx a = 1 ∧ qshLayerIdx b = 1 then
      H₂ (r, qshSpinIdx a) (r', qshSpinIdx b)
    else if qshLayerIdx a ≠ qshLayerIdx b ∧ r = r' ∧ qshSpinIdx a = qshSpinIdx b then
      (μ : ℂ)
    else 0

/-- Entrywise evaluation of `qshBilayerHam`. -/
@[simp]
theorem qshBilayerHam_apply {α : Type*} [DecidableEq α]
    (H₁ H₂ : Matrix (α × Fin 2) (α × Fin 2) ℂ) (μ : ℝ) (r r' : α) (a b : Fin 4) :
    qshBilayerHam H₁ H₂ μ (r, a) (r', b) =
      if qshLayerIdx a = 0 ∧ qshLayerIdx b = 0 then
        H₁ (r, qshSpinIdx a) (r', qshSpinIdx b)
      else if qshLayerIdx a = 1 ∧ qshLayerIdx b = 1 then
        H₂ (r, qshSpinIdx a) (r', qshSpinIdx b)
      else if qshLayerIdx a ≠ qshLayerIdx b ∧ r = r' ∧ qshSpinIdx a = qshSpinIdx b then
        (μ : ℂ)
      else 0 := by
  rfl

/-- At $\mu = 0$, `qshBilayerHam H₁ H₂ 0` has zero matrix elements between the two Chern layers. -/
theorem qshBilayerHam_zero_offDiag {α : Type*} [DecidableEq α]
    (H₁ H₂ : Matrix (α × Fin 2) (α × Fin 2) ℂ) (r r' : α) {a b : Fin 4}
    (hab : qshLayerIdx a ≠ qshLayerIdx b) :
    qshBilayerHam H₁ H₂ 0 (r, a) (r', b) = 0 := by
  rw [qshBilayerHam_apply]
  rcases Fin.exists_fin_two.mp ⟨qshLayerIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨qshLayerIdx b, rfl⟩ with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · simp [ha, hb]
  · simp [ha, hb]
  · exact absurd (ha.trans hb.symm) hab

private lemma conjTranspose_qshBilayerHam {α : Type*} [DecidableEq α]
    (H₁ H₂ : Matrix (α × Fin 2) (α × Fin 2) ℂ) (μ : ℝ) :
    (qshBilayerHam H₁ H₂ μ)ᴴ = qshBilayerHam H₁ᴴ H₂ᴴ μ := by
  ext ⟨r, a⟩ ⟨r', b⟩
  simp only [Matrix.conjTranspose_apply, qshBilayerHam_apply]
  rcases Fin.exists_fin_two.mp ⟨qshLayerIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨qshLayerIdx b, rfl⟩ with hb | hb
  · simp [ha, hb]
  · simp only [ha, hb, zero_ne_one, and_false, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    by_cases hrr : r = r' <;> by_cases hss : qshSpinIdx a = qshSpinIdx b <;>
      simp [hrr, hss, eq_comm]
  · simp only [ha, hb, one_ne_zero, and_false, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    by_cases hrr : r = r' <;> by_cases hss : qshSpinIdx a = qshSpinIdx b <;>
      simp [hrr, hss, eq_comm]
  · simp [ha, hb]

/-- Real-space open-boundary-condition (OBC) tight-binding Hamiltonian of a two-layer
non-Hermitian quantum spin Hall (QSH) bilayer on an arbitrary finite lattice domain $S$, coupling
opposite-chirality Chern layers $H_{\mathrm{Ch}}(m_1, +\gamma)$ and
$H_{\mathrm{Ch}}(-m_2, -\gamma)$ via onsite parallel helical tunneling $\mu \mathbbm{1}_2$. -/
noncomputable def qshRealSpaceOBC (S : Finset (ℤ × ℤ)) (m₁ m₂ γ μ : ℝ) :
    Matrix (S × Fin 4) (S × Fin 4) ℂ :=
  qshBilayerHam (chernRealSpaceOBC S m₁ γ) (chernRealSpaceOBC S (-m₂) (-γ)) μ

/-- Definitional expansion of `qshRealSpaceOBC`. -/
theorem qshRealSpaceOBC_def (S : Finset (ℤ × ℤ)) (m₁ m₂ γ μ : ℝ) :
    qshRealSpaceOBC S m₁ m₂ γ μ =
      qshBilayerHam (chernRealSpaceOBC S m₁ γ) (chernRealSpaceOBC S (-m₂) (-γ)) μ := by
  rfl

/-- QSH-bilayer copy index ($0$ or $1$) inside an 8-component stacked-QSH index `a : Fin 8`. -/
@[expose] def stackCopyIdx (a : Fin 8) : Fin 2 := ⟨a.val / 4, Nat.div_lt_of_lt_mul a.isLt⟩

/-- Definitional expansion of `stackCopyIdx`. -/
theorem stackCopyIdx_def (a : Fin 8) :
    stackCopyIdx a = ⟨a.val / 4, Nat.div_lt_of_lt_mul a.isLt⟩ := by
  rfl

/-- Intra-QSH 4-component index inside an 8-component stacked-QSH index `a : Fin 8`. -/
@[expose] def stackQshIdx (a : Fin 8) : Fin 4 := ⟨a.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Definitional expansion of `stackQshIdx`. -/
theorem stackQshIdx_def (a : Fin 8) :
    stackQshIdx a = ⟨a.val % 4, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- Intra-QSH Chern-layer index ($0$ or $1$) inside an 8-component index `a : Fin 8`. -/
@[expose] def stackChernIdx (a : Fin 8) : Fin 2 := ⟨(a.val / 2) % 2, Nat.mod_lt _ (by decide)⟩

/-- Definitional expansion of `stackChernIdx`. -/
theorem stackChernIdx_def (a : Fin 8) :
    stackChernIdx a = ⟨(a.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- Sublattice/spin index ($0$ or $1$) inside an 8-component index `a : Fin 8`. -/
@[expose] def stackSpinIdx (a : Fin 8) : Fin 2 := ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩

/-- Definitional expansion of `stackSpinIdx`. -/
theorem stackSpinIdx_def (a : Fin 8) :
    stackSpinIdx a = ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- Generic four-layer stacked-QSH assembly over site type `α`, coupling two QSH bilayers
`Q₁, Q₂` with onsite inter-QSH anti-parallel helical tunneling
$\nu \sigma_x \otimes \mathbbm{1}_2$. -/
noncomputable def stackedQshHam {α : Type*} [DecidableEq α]
    (Q₁ Q₂ : Matrix (α × Fin 4) (α × Fin 4) ℂ) (ν : ℝ) :
    Matrix (α × Fin 8) (α × Fin 8) ℂ :=
  Matrix.of fun (r, a) (r', b) ↦
    if stackCopyIdx a = 0 ∧ stackCopyIdx b = 0 then
      Q₁ (r, stackQshIdx a) (r', stackQshIdx b)
    else if stackCopyIdx a = 1 ∧ stackCopyIdx b = 1 then
      Q₂ (r, stackQshIdx a) (r', stackQshIdx b)
    else if stackCopyIdx a ≠ stackCopyIdx b ∧ r = r' ∧
        stackChernIdx a ≠ stackChernIdx b ∧ stackSpinIdx a = stackSpinIdx b then
      (ν : ℂ)
    else 0

/-- Entrywise evaluation of `stackedQshHam`. -/
@[simp]
theorem stackedQshHam_apply {α : Type*} [DecidableEq α]
    (Q₁ Q₂ : Matrix (α × Fin 4) (α × Fin 4) ℂ) (ν : ℝ) (r r' : α) (a b : Fin 8) :
    stackedQshHam Q₁ Q₂ ν (r, a) (r', b) =
      if stackCopyIdx a = 0 ∧ stackCopyIdx b = 0 then
        Q₁ (r, stackQshIdx a) (r', stackQshIdx b)
      else if stackCopyIdx a = 1 ∧ stackCopyIdx b = 1 then
        Q₂ (r, stackQshIdx a) (r', stackQshIdx b)
      else if stackCopyIdx a ≠ stackCopyIdx b ∧ r = r' ∧
          stackChernIdx a ≠ stackChernIdx b ∧ stackSpinIdx a = stackSpinIdx b then
        (ν : ℂ)
      else 0 := by
  rfl

/-- At $\nu = 0$, `stackedQshHam Q₁ Q₂ 0` has zero matrix elements between the two QSH bilayers
(Fig. 2(b)). -/
theorem stackedQshHam_zero_offDiag {α : Type*} [DecidableEq α]
    (Q₁ Q₂ : Matrix (α × Fin 4) (α × Fin 4) ℂ) (r r' : α) {a b : Fin 8}
    (hab : stackCopyIdx a ≠ stackCopyIdx b) :
    stackedQshHam Q₁ Q₂ 0 (r, a) (r', b) = 0 := by
  rw [stackedQshHam_apply]
  rcases Fin.exists_fin_two.mp ⟨stackCopyIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨stackCopyIdx b, rfl⟩ with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · simp [ha, hb]
  · simp [ha, hb]
  · exact absurd (ha.trans hb.symm) hab

private lemma conjTranspose_stackedQshHam {α : Type*} [DecidableEq α]
    (Q₁ Q₂ : Matrix (α × Fin 4) (α × Fin 4) ℂ) (ν : ℝ) :
    (stackedQshHam Q₁ Q₂ ν)ᴴ = stackedQshHam Q₁ᴴ Q₂ᴴ ν := by
  ext ⟨r, a⟩ ⟨r', b⟩
  simp only [Matrix.conjTranspose_apply, stackedQshHam_apply]
  rcases Fin.exists_fin_two.mp ⟨stackCopyIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨stackCopyIdx b, rfl⟩ with hb | hb
  · simp [ha, hb]
  · simp only [ha, hb, zero_ne_one, and_false, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    by_cases hrr : r = r' <;> by_cases hcc : stackChernIdx a = stackChernIdx b <;>
      by_cases hss : stackSpinIdx a = stackSpinIdx b <;>
      simp [hrr, hcc, hss, eq_comm]
  · simp only [ha, hb, one_ne_zero, and_false, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    by_cases hrr : r = r' <;> by_cases hcc : stackChernIdx a = stackChernIdx b <;>
      by_cases hss : stackSpinIdx a = stackSpinIdx b <;>
      simp [hrr, hcc, hss, eq_comm]
  · simp [ha, hb]

/-- Real-space open-boundary-condition (OBC) tight-binding Hamiltonian of the four-layer
non-Hermitian stacked-QSH system on an arbitrary finite lattice domain $S \subset \mathbb{Z}^2$
(rectangular or fractal), with intra-QSH parallel helical coupling $\mu$ and inter-QSH
anti-parallel helical coupling $\nu \sigma_x \otimes \mathbbm{1}_2$. -/
noncomputable def stackedQshRealSpaceOBC (S : Finset (ℤ × ℤ))
    (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) : Matrix (S × Fin 8) (S × Fin 8) ℂ :=
  stackedQshHam (qshRealSpaceOBC S m₁ m₂ γ₁ μ) (qshRealSpaceOBC S m₃ m₄ γ₂ μ) ν

/-- Definitional expansion of `stackedQshRealSpaceOBC`. -/
theorem stackedQshRealSpaceOBC_def (S : Finset (ℤ × ℤ))
    (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) :
    stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν =
      stackedQshHam (qshRealSpaceOBC S m₁ m₂ γ₁ μ) (qshRealSpaceOBC S m₃ m₄ γ₂ μ) ν := by
  rfl

/-- At $\nu = 0$ (Fig. 2(b)), `stackedQshRealSpaceOBC` decouples into two independent two-layer
QSH Hamiltonians with zero inter-QSH matrix elements. -/
theorem stackedQshRealSpaceOBC_nu_zero_offDiag (S : Finset (ℤ × ℤ))
    (m₁ m₂ m₃ m₄ γ₁ γ₂ μ : ℝ) (r r' : S) {a b : Fin 8}
    (hab : stackCopyIdx a ≠ stackCopyIdx b) :
    stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ₁ γ₂ μ 0 (r, a) (r', b) = 0 :=
  stackedQshHam_zero_offDiag _ _ r r' hab

/-- At $\mu = 0$ (Fig. 2(c)), intra-QSH parallel tunneling vanishes within each QSH copy,
breaking four-layer connectivity into two disconnected opposite-chirality anti-parallel dimers
$\{0, 3\}$ and $\{1, 2\}$. -/
theorem stackedQshRealSpaceOBC_mu_zero_sameCopy_offDiag (S : Finset (ℤ × ℤ))
    (m₁ m₂ m₃ m₄ γ₁ γ₂ ν : ℝ) (r r' : S) {a b : Fin 8}
    (hcopy : stackCopyIdx a = stackCopyIdx b) (hchern : stackChernIdx a ≠ stackChernIdx b) :
    stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ₁ γ₂ 0 ν (r, a) (r', b) = 0 := by
  rw [stackedQshRealSpaceOBC_def, stackedQshHam_apply, qshRealSpaceOBC_def, qshRealSpaceOBC_def]
  have hlayer : qshLayerIdx (stackQshIdx a) ≠ qshLayerIdx (stackQshIdx b) := by
    intro h
    apply hchern
    fin_cases a <;> fin_cases b <;> revert h hcopy <;> decide
  rcases Fin.exists_fin_two.mp ⟨stackCopyIdx a, rfl⟩ with ha | ha
  · have hb : stackCopyIdx b = 0 := hcopy.symm.trans ha
    simp [ha, hb, qshBilayerHam_zero_offDiag _ _ r r' hlayer]
  · have hb : stackCopyIdx b = 1 := hcopy.symm.trans ha
    simp [ha, hb, qshBilayerHam_zero_offDiag _ _ r r' hlayer]

private lemma conjTranspose_stackedQshRealSpaceOBC (S : Finset (ℤ × ℤ))
    (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) :
    (stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)ᴴ =
      stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ (-γ₁) (-γ₂) μ ν := by
  simp only [stackedQshRealSpaceOBC_def, qshRealSpaceOBC_def, conjTranspose_stackedQshHam,
    conjTranspose_qshBilayerHam, conjTranspose_chernRealSpaceOBC, neg_neg]

/-- Single-layer Chern insulator Hamiltonian on an $L_x \times L_y$ discrete torus with double
periodic boundary conditions (PBC). -/
noncomputable def chernRealSpacePBC (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (m γ : ℝ) :
    Matrix ((Fin Lx × Fin Ly) × Fin 2) ((Fin Lx × Fin Ly) × Fin 2) ℂ :=
  Matrix.of fun (r, s) (r', s') ↦
    (if r' = r then chernOnsiteBlock m γ s s' else 0) +
    (if r' = (r.1 + 1, r.2) then chernHopPlusX s s' else 0) +
    (if r' = (r.1 - 1, r.2) then chernHopMinusX s s' else 0) +
    (if r' = (r.1, r.2 + 1) then chernHopPlusY s s' else 0) +
    (if r' = (r.1, r.2 - 1) then chernHopMinusY s s' else 0)

/-- Entrywise expansion of `chernRealSpacePBC` on the discrete torus `Fin Lx × Fin Ly`. -/
@[simp]
theorem chernRealSpacePBC_apply (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (m γ : ℝ)
    (r r' : Fin Lx × Fin Ly) (s s' : Fin 2) :
    chernRealSpacePBC Lx Ly m γ (r, s) (r', s') =
      (if r' = r then chernOnsiteBlock m γ s s' else 0) +
      (if r' = (r.1 + 1, r.2) then chernHopPlusX s s' else 0) +
      (if r' = (r.1 - 1, r.2) then chernHopMinusX s s' else 0) +
      (if r' = (r.1, r.2 + 1) then chernHopPlusY s s' else 0) +
      (if r' = (r.1, r.2 - 1) then chernHopMinusY s s' else 0) := by
  rfl

/-- Two-layer QSH bilayer Hamiltonian on an $L_x \times L_y$ discrete torus with double PBC. -/
noncomputable def qshRealSpacePBC (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (m₁ m₂ γ μ : ℝ) :
    Matrix ((Fin Lx × Fin Ly) × Fin 4) ((Fin Lx × Fin Ly) × Fin 4) ℂ :=
  qshBilayerHam (chernRealSpacePBC Lx Ly m₁ γ) (chernRealSpacePBC Lx Ly (-m₂) (-γ)) μ

/-- Definitional expansion of `qshRealSpacePBC`. -/
theorem qshRealSpacePBC_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (m₁ m₂ γ μ : ℝ) :
    qshRealSpacePBC Lx Ly m₁ m₂ γ μ =
      qshBilayerHam (chernRealSpacePBC Lx Ly m₁ γ) (chernRealSpacePBC Lx Ly (-m₂) (-γ)) μ := by
  rfl

/-- Real-space double-periodic-boundary-condition (PBC) tight-binding Hamiltonian of the
four-layer non-Hermitian stacked-QSH system on an $L_x \times L_y$ discrete torus. -/
noncomputable def stackedQshRealSpacePBC (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) :
    Matrix ((Fin Lx × Fin Ly) × Fin 8) ((Fin Lx × Fin Ly) × Fin 8) ℂ :=
  stackedQshHam (qshRealSpacePBC Lx Ly m₁ m₂ γ₁ μ) (qshRealSpacePBC Lx Ly m₃ m₄ γ₂ μ) ν

/-- Definitional expansion of `stackedQshRealSpacePBC`. -/
theorem stackedQshRealSpacePBC_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) :
    stackedQshRealSpacePBC Lx Ly m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν =
      stackedQshHam (qshRealSpacePBC Lx Ly m₁ m₂ γ₁ μ)
        (qshRealSpacePBC Lx Ly m₃ m₄ γ₂ μ) ν := by
  rfl

end TightBindingHamiltonians

/-! ### Section 3: Time Evolution, Hermitian Unitarity, and QSH-Swap Pseudo-Hermiticity -/

section DynamicsAndPseudoHermiticity

/-- Continuous-time Schr\"{o}dinger evolution $\Psi(t) = \exp(-i H t)\Psi_0$ generated by a
finite-dimensional tight-binding Hamiltonian $H$. -/
noncomputable def timeEvolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) (ψ₀ : ι → ℂ) : ι → ℂ :=
  NormedSpace.exp ((-Complex.I * t) • H) *ᵥ ψ₀

/-- Definitional expansion of `timeEvolution`. -/
theorem timeEvolution_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) (ψ₀ : ι → ℂ) :
    timeEvolution H t ψ₀ = NormedSpace.exp ((-Complex.I * t) • H) *ᵥ ψ₀ := by
  rfl

/-- Initial value $\Psi(0) = \Psi_0$ of continuous-time Schr\"{o}dinger evolution. -/
@[simp]
theorem timeEvolution_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (ψ₀ : ι → ℂ) :
    timeEvolution H 0 ψ₀ = ψ₀ := by
  simp [timeEvolution_def]

/-- Linear combination law for `timeEvolution`. -/
theorem timeEvolution_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) (ψ₁ ψ₂ : ι → ℂ) :
    timeEvolution H t (ψ₁ + ψ₂) = timeEvolution H t ψ₁ + timeEvolution H t ψ₂ := by
  simp [timeEvolution_def, Matrix.mulVec_add]

/-- Complex scalar homogeneity of `timeEvolution`. -/
theorem timeEvolution_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) (c : ℂ) (ψ₀ : ι → ℂ) :
    timeEvolution H t (c • ψ₀) = c • timeEvolution H t ψ₀ := by
  simp [timeEvolution_def, Matrix.mulVec_smul]

/-- In the Hermitian limit ($\gamma = 0$), `chernRealSpaceOBC S m 0` is Hermitian on any finite
domain $S$. -/
theorem isHermitian_chernRealSpaceOBC_zero (S : Finset (ℤ × ℤ)) (m : ℝ) :
    (chernRealSpaceOBC S m 0).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_chernRealSpaceOBC, neg_zero]

/-- In the Hermitian limit ($\gamma = 0$), `qshRealSpaceOBC S m₁ m₂ 0 μ` is Hermitian on any
finite domain $S$. -/
theorem isHermitian_qshRealSpaceOBC_zero (S : Finset (ℤ × ℤ)) (m₁ m₂ μ : ℝ) :
    (qshRealSpaceOBC S m₁ m₂ 0 μ).IsHermitian := by
  simp only [Matrix.IsHermitian, qshRealSpaceOBC_def, conjTranspose_qshBilayerHam,
    conjTranspose_chernRealSpaceOBC, neg_zero]

/-- In the Hermitian limit ($\gamma_1 = \gamma_2 = 0$),
`stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ 0 0 μ ν` is Hermitian on any finite domain $S$. -/
theorem isHermitian_stackedQshRealSpaceOBC_zero (S : Finset (ℤ × ℤ))
    (m₁ m₂ m₃ m₄ μ ν : ℝ) :
    (stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ 0 0 μ ν).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_stackedQshRealSpaceOBC, neg_zero]

/-- For any Hermitian Hamiltonian $H$, the continuous-time propagator $\exp(-i H t)$ is unitary. -/
theorem exp_neg_I_smul_mem_unitaryGroup_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * t) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose]
  have hskew : ((-Complex.I * (t : ℂ)) • H)ᴴ = -((-Complex.I * (t : ℂ)) • H) := by
    rw [Matrix.conjTranspose_smul, hH.eq, star_mul', star_neg, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, neg_neg, ← neg_smul]
    congr 1
    ring
  rw [hskew]
  exact Matrix.exp_mul_exp_neg _

/-- Exact probability conservation: for any Hermitian Hamiltonian $H$ and any $t \in \mathbb{R}$,
continuous-time evolution preserves the total squared norm $\sum_i \|\Psi(t)_i\|^2$. -/
theorem sum_norm_sq_timeEvolution_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) (ψ₀ : ι → ℂ) :
    ∑ i : ι, ‖timeEvolution H t ψ₀ i‖ ^ 2 = ∑ i : ι, ‖ψ₀ i‖ ^ 2 := by
  let U : Matrix ι ι ℂ := NormedSpace.exp ((-Complex.I * t) • H)
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := exp_neg_I_smul_mem_unitaryGroup_of_isHermitian hH t
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hnorm_eq : ∀ v : ι → ℂ, ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
    intro v
    rw [Complex.ofReal_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [hnorm_eq, hnorm_eq, timeEvolution_def]
  change star (U *ᵥ ψ₀) ⬝ᵥ (U *ᵥ ψ₀) = star ψ₀ ⬝ᵥ ψ₀
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]

/-- Involution on `Fin 8` exchanging the two QSH copies ($a \mapsto (a + 4) \bmod 8$). -/
@[expose] def swapQshCopy (a : Fin 8) : Fin 8 :=
  ⟨(a.val + 4) % 8, Nat.mod_lt _ (by decide)⟩

/-- Definitional expansion of `swapQshCopy`. -/
theorem swapQshCopy_def (a : Fin 8) :
    swapQshCopy a = ⟨(a.val + 4) % 8, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- `swapQshCopy` is an involution on `Fin 8`. -/
@[simp]
theorem swapQshCopy_involutive (a : Fin 8) : swapQshCopy (swapQshCopy a) = a := by
  fin_cases a <;> rfl

/-- `swapQshCopy` flips the QSH copy index $0 \leftrightarrow 1$. -/
@[simp]
theorem stackCopyIdx_swapQshCopy (a : Fin 8) :
    stackCopyIdx (swapQshCopy a) = if stackCopyIdx a = 0 then 1 else 0 := by
  fin_cases a <;> rfl

/-- `swapQshCopy` preserves the intra-QSH 4-component index. -/
@[simp]
theorem stackQshIdx_swapQshCopy (a : Fin 8) :
    stackQshIdx (swapQshCopy a) = stackQshIdx a := by
  fin_cases a <;> rfl

/-- `swapQshCopy` preserves the intra-QSH Chern-layer index. -/
@[simp]
theorem stackChernIdx_swapQshCopy (a : Fin 8) :
    stackChernIdx (swapQshCopy a) = stackChernIdx a := by
  fin_cases a <;> rfl

/-- `swapQshCopy` preserves the sublattice/spin index. -/
@[simp]
theorem stackSpinIdx_swapQshCopy (a : Fin 8) :
    stackSpinIdx (swapQshCopy a) = stackSpinIdx a := by
  fin_cases a <;> rfl

/-- QSH-layer swap metric $\eta$ on $S \times \mathrm{Fin}\,8$, exchanging the two QSH copies
($\mathrm{QSH}_1 \leftrightarrow \mathrm{QSH}_2$) at every lattice site $\mathbf{r} \in S$. -/
def realSpaceSwapMetric (S : Finset (ℤ × ℤ)) : Matrix (S × Fin 8) (S × Fin 8) ℂ :=
  Matrix.of fun (r, a) (r', b) ↦ if r = r' ∧ b = swapQshCopy a then 1 else 0

/-- Entrywise evaluation of `realSpaceSwapMetric`. -/
@[simp, grind =]
theorem realSpaceSwapMetric_apply (S : Finset (ℤ × ℤ)) (r r' : S) (a b : Fin 8) :
    realSpaceSwapMetric S (r, a) (r', b) = if r = r' ∧ b = swapQshCopy a then 1 else 0 := by
  rfl

private lemma realSpaceSwapMetric_isHermitian (S : Finset (ℤ × ℤ)) :
    (realSpaceSwapMetric S).IsHermitian := by
  ext ⟨r, a⟩ ⟨r', b⟩
  simp only [Matrix.conjTranspose_apply, realSpaceSwapMetric_apply]
  have h2 : (a = swapQshCopy b) ↔ (b = swapQshCopy a) :=
    ⟨fun h ↦ by rw [h, swapQshCopy_involutive], fun h ↦ by rw [h, swapQshCopy_involutive]⟩
  split_ifs with ha hb hb
  · exact star_one ℂ
  · exact absurd ⟨ha.1.symm, h2.mp ha.2⟩ hb
  · exact absurd ⟨hb.1.symm, h2.mpr hb.2⟩ ha
  · exact star_zero ℂ

private lemma mul_realSpaceSwapMetric_apply {S : Finset (ℤ × ℤ)}
    (A : Matrix (S × Fin 8) (S × Fin 8) ℂ) (r r' : S) (a b : Fin 8) :
    (A * realSpaceSwapMetric S) (r, a) (r', b) = A (r, a) (r', swapQshCopy b) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r']
  · rw [Finset.sum_eq_single (swapQshCopy b)]
    · simp [realSpaceSwapMetric_apply, swapQshCopy_involutive]
    · intro y _ hy
      have hby : b ≠ swapQshCopy y := fun h ↦ hy (by rw [h, swapQshCopy_involutive])
      simp [realSpaceSwapMetric_apply, hby]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ ↦ by simp [realSpaceSwapMetric_apply, hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma realSpaceSwapMetric_mul_apply {S : Finset (ℤ × ℤ)}
    (A : Matrix (S × Fin 8) (S × Fin 8) ℂ) (r r' : S) (a b : Fin 8) :
    (realSpaceSwapMetric S * A) (r, a) (r', b) = A (r, swapQshCopy a) (r', b) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single (swapQshCopy a)]
    · simp [realSpaceSwapMetric_apply]
    · intro y _ hy
      simp [realSpaceSwapMetric_apply, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ ↦ by simp [realSpaceSwapMetric_apply, hx.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma realSpaceSwapMetric_mul_self (S : Finset (ℤ × ℤ)) :
    realSpaceSwapMetric S * realSpaceSwapMetric S = 1 := by
  ext ⟨r, a⟩ ⟨r', b⟩
  have hba : (swapQshCopy b = swapQshCopy a) ↔ (b = a) :=
    ⟨fun h ↦ by simpa [swapQshCopy_involutive] using congrArg swapQshCopy h,
     congrArg swapQshCopy⟩
  rw [mul_realSpaceSwapMetric_apply, realSpaceSwapMetric_apply]
  simp only [hba, Matrix.one_apply, Prod.mk.injEq, eq_comm]

private lemma isUnit_realSpaceSwapMetric (S : Finset (ℤ × ℤ)) :
    IsUnit (realSpaceSwapMetric S) :=
  isUnit_iff_exists.mpr ⟨realSpaceSwapMetric S, realSpaceSwapMetric_mul_self S,
    realSpaceSwapMetric_mul_self S⟩

/-- For any finite domain $S \subset \mathbb{Z}^2$ (rectangular or fractal) and any parameters
$m_1, m_2, \gamma, \mu, \nu \in \mathbb{R}$, the swap metric `realSpaceSwapMetric S` is Hermitian
and invertible, and intertwines the opposite-NHSE stacked-QSH Hamiltonian with its conjugate
transpose: $H^\dagger \eta = \eta H$. -/
theorem stackedQshRealSpaceOBC_swap_conjTranspose (S : Finset (ℤ × ℤ)) (m₁ m₂ γ μ ν : ℝ) :
    (realSpaceSwapMetric S).IsHermitian ∧ IsUnit (realSpaceSwapMetric S) ∧
      (stackedQshRealSpaceOBC S m₁ m₂ m₁ m₂ γ (-γ) μ ν)ᴴ * realSpaceSwapMetric S =
        realSpaceSwapMetric S * stackedQshRealSpaceOBC S m₁ m₂ m₁ m₂ γ (-γ) μ ν := by
  refine ⟨realSpaceSwapMetric_isHermitian S, isUnit_realSpaceSwapMetric S, ?_⟩
  ext ⟨r, a⟩ ⟨r', b⟩
  rw [mul_realSpaceSwapMetric_apply, realSpaceSwapMetric_mul_apply,
    conjTranspose_stackedQshRealSpaceOBC]
  simp only [stackedQshRealSpaceOBC_def, stackedQshHam_apply, stackCopyIdx_swapQshCopy,
    stackQshIdx_swapQshCopy, stackChernIdx_swapQshCopy, stackSpinIdx_swapQshCopy, neg_neg]
  rcases Fin.exists_fin_two.mp ⟨stackCopyIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨stackCopyIdx b, rfl⟩ with hb | hb <;>
    simp [ha, hb]

private lemma charpoly_map_starRingEnd_of_conjTranspose_mul_eq
    {n : Type*} [Fintype n] [DecidableEq n] {H η : Matrix n n ℂ}
    (hη : IsUnit η) (hinter : Hᴴ * η = η * H) :
    H.charpoly.map (starRingEnd ℂ) = H.charpoly := by
  have hd : IsUnit η.det := (Matrix.isUnit_iff_isUnit_det η).mp hη
  have hconj : Hᴴ = η * H * η⁻¹ := by
    calc Hᴴ = Hᴴ * (η * η⁻¹) := by rw [Matrix.mul_nonsing_inv η hd, Matrix.mul_one]
      _ = (Hᴴ * η) * η⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = η * H * η⁻¹ := by rw [hinter]
  have hcpH : Hᴴ.charpoly = H.charpoly.map (starRingEnd ℂ) := by
    change (Hᵀ.map (starRingEnd ℂ)).charpoly = H.charpoly.map (starRingEnd ℂ)
    rw [Matrix.charpoly_map, Matrix.charpoly_transpose]
  rw [← hcpH, hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul η hd, Matrix.one_mul]

private lemma exists_eigenvector_star_iff_of_charpoly_map_starRingEnd
    {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hcp : H.charpoly.map (starRingEnd ℂ) = H.charpoly) (E : ℂ) :
    (∃ v ≠ 0, H *ᵥ v = (star E) • v) ↔ ∃ v ≠ 0, H *ᵥ v = E • v := by
  have heig_iff (μ : ℂ) : (∃ v ≠ 0, H *ᵥ v = μ • v) ↔ Polynomial.IsRoot H.charpoly μ := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    have hsc : (Matrix.scalar n μ - H) *ᵥ v = μ • v - H *ᵥ v := by
      ext i; simp [Matrix.sub_mulVec, Matrix.scalar_apply]
    rw [hsc, sub_eq_zero, eq_comm]
  have hroot_iff : Polynomial.IsRoot H.charpoly (star E) ↔ Polynomial.IsRoot H.charpoly E := by
    have heval : H.charpoly.eval (star E) = star (H.charpoly.eval E) := by
      conv_lhs => rw [← hcp]
      simpa only [starRingEnd_apply] using
        Polynomial.eval_map_apply (starRingEnd ℂ) E (p := H.charpoly)
    rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, heval, star_eq_zero]
  rw [heig_iff, heig_iff, hroot_iff]

/-- Characteristic polynomial of the opposite-NHSE stacked-QSH Hamiltonian on any domain $S$ is
invariant under complex conjugation (i.e. has real coefficients). -/
theorem stackedQshRealSpaceOBC_charpoly_map_conj (S : Finset (ℤ × ℤ)) (m₁ m₂ γ μ ν : ℝ) :
    (stackedQshRealSpaceOBC S m₁ m₂ m₁ m₂ γ (-γ) μ ν).charpoly.map (starRingEnd ℂ) =
      (stackedQshRealSpaceOBC S m₁ m₂ m₁ m₂ γ (-γ) μ ν).charpoly :=
  let h := stackedQshRealSpaceOBC_swap_conjTranspose S m₁ m₂ γ μ ν
  charpoly_map_starRingEnd_of_conjTranspose_mul_eq h.2.1 h.2.2

/-- Every coefficient of the characteristic polynomial of the opposite-NHSE stacked-QSH
Hamiltonian has zero imaginary part. -/
theorem stackedQshRealSpaceOBC_charpoly_coeff_im (S : Finset (ℤ × ℤ)) (m₁ m₂ γ μ ν : ℝ)
    (k : ℕ) :
    ((stackedQshRealSpaceOBC S m₁ m₂ m₁ m₂ γ (-γ) μ ν).charpoly.coeff k).im = 0 := by
  have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff k)
    (stackedQshRealSpaceOBC_charpoly_map_conj S m₁ m₂ γ μ ν)
  rw [Polynomial.coeff_map, starRingEnd_apply] at h
  exact Complex.conj_eq_iff_im.mp h

/-- Complex eigenvalues of the opposite-NHSE stacked-QSH Hamiltonian on any domain $S$ occur in
complex-conjugate pairs. -/
theorem stackedQshRealSpaceOBC_eigenvalue_conj_iff (S : Finset (ℤ × ℤ)) (m₁ m₂ γ μ ν : ℝ)
    (E : ℂ) :
    (∃ v ≠ 0, stackedQshRealSpaceOBC S m₁ m₂ m₁ m₂ γ (-γ) μ ν *ᵥ v = (star E) • v) ↔
      ∃ v ≠ 0, stackedQshRealSpaceOBC S m₁ m₂ m₁ m₂ γ (-γ) μ ν *ᵥ v = E • v :=
  exists_eigenvector_star_iff_of_charpoly_map_starRingEnd
    (stackedQshRealSpaceOBC_charpoly_map_conj S m₁ m₂ γ μ ν) E

end DynamicsAndPseudoHermiticity

end Papers.arxiv_2507_17295
