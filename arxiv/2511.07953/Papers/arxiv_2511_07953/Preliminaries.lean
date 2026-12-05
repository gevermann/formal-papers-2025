module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Battistoni, Aris Daniilidis,
   Carlo Alberto De Bernardi, Enrico Miglierina, "Characterization of regularity via variational
   stability of alternating projections sequences", arXiv:2511.07953,
   https://arxiv.org/abs/2511.07953. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Preliminaries: Set Convergence, Metric Projections, Regularity, and d-Stability

Preliminary definitions and foundational facts for two-set convex feasibility, set convergence,
Hilbert-space metric projections, alternating projections, regularity, and $d$-stability under
standard Lean axioms:

1. **Set-to-set distance and best approximation sets**: `setEDist`, `setDist`, `bestApproxLeft`
   ($E$), `bestApproxRight` ($F$), intersection collapse, and disjointness equivalence.
2. **Excess, Hausdorff, and Attouch–Wets convergence**: `setExcess`, `HausdorffTendsto`,
   `boundedExcess`, `boundedHausdorffEDist`, `boundedHausdorffDist`, `AttouchWetsTendsto`, uniform
   distance-function characterizations, and ball-exhaustion criteria.
3. **Metric projections, alternating projections, and displacement**: `metricProj`, hyperplane and
   half-space formulas, affine linearity and subset stability, `altProjIter`, `altProjSeqA`,
   `altProjSeqB`, `pertAltProjSeqA`, `pertAltProjSeqB`, `displacementVec`, and the Bauschke–Borwein
   identities.
4. **Weak-compactness sum and difference closedness**: closedness of $C + K$, $K + C$, and $K - C$
   in a Hilbert space for closed convex $C, K$ with $K$ bounded.
5. **Regularity, bounded regularity, $d$-stability, and translation invariance**: `IsRegularPair`,
   `IsBoundedlyRegularPair`, `IsDStablePair`, nonemptiness of $E, F$, real `Metric.infDist`
   characterization, bounded-$E$ equivalence, and simultaneous translation invariance.

## Main declarations

- `Papers.arxiv_2511_07953.setEDist`, `Papers.arxiv_2511_07953.setDist`,
  `Papers.arxiv_2511_07953.bestApproxLeft`, `Papers.arxiv_2511_07953.bestApproxRight`
- `Papers.arxiv_2511_07953.HausdorffTendsto`, `Papers.arxiv_2511_07953.boundedHausdorffEDist`,
  `Papers.arxiv_2511_07953.AttouchWetsTendsto`,
  `Papers.arxiv_2511_07953.attouchWetsTendsto_of_hausdorffEDist_inter_closedBall_le`
- `Papers.arxiv_2511_07953.metricProj`, `Papers.arxiv_2511_07953.metricProjAffineMap`,
  `Papers.arxiv_2511_07953.eq_metricProj_of_subset`, `Papers.arxiv_2511_07953.altProjIter`,
  `Papers.arxiv_2511_07953.pertAltProjSeqA`, `Papers.arxiv_2511_07953.pertAltProjSeqB`,
  `Papers.arxiv_2511_07953.displacementVec`
- `Papers.arxiv_2511_07953.isClosed_add_of_isClosed_convex_isBounded`,
  `Papers.arxiv_2511_07953.isClosed_sub_of_isClosed_convex_isBounded`
- `Papers.arxiv_2511_07953.IsRegularPair`, `Papers.arxiv_2511_07953.IsBoundedlyRegularPair`,
  `Papers.arxiv_2511_07953.IsDStablePair`, `Papers.arxiv_2511_07953.isDStablePair_iff_infDist`

## Source correspondence

Anchored to `arXiv:2511.07953` (`alternatingBDDM-arxivmay2026.tex`, Sections 1 and 2):
`\eqref{eq:E,F}`, `\eqref{eq:alternProjDef}`, `\eqref{eq:var-alt-proj}`,
`Definition \ref{def:perturbedseq}`, `Definition \ref{def:AW}`,
`Fact \ref{fact: AW-intersection balls}`, `Fact \ref{fact: carabinieri per proiezioni}`,
`\eqref{eq:displ}`, `Fact \ref{fact: BB93}`, and `Definition \ref{def: regularity}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set Topology Bornology
open scoped Affine ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_07953

/-! ### 1. Set-to-Set Distance and Best Approximation Sets -/

section SetDist
variable {H : Type*} [NormedAddCommGroup H]

/-- Extended distance $\inf_{a \in A} \inf_{b \in B} \mathrm{edist}(a, b)$ between `A` and `B`. -/
noncomputable def setEDist (A B : Set H) : ℝ≥0∞ := ⨅ a ∈ A, Metric.infEDist a B
/-- Definitional unfolding of `setEDist`. -/
theorem setEDist_def (A B : Set H) : setEDist A B = ⨅ a ∈ A, Metric.infEDist a B := rfl

/-- Real distance $\mathrm{dist}(A, B) = (\mathrm{setEDist}(A, B)).\mathrm{toReal}$. -/
noncomputable def setDist (A B : Set H) : ℝ := (setEDist A B).toReal
/-- Definitional unfolding of `setDist`. -/
theorem setDist_def (A B : Set H) : setDist A B = (setEDist A B).toReal := rfl
/-- Nonnegativity of `setDist A B`. -/
theorem setDist_nonneg (A B : Set H) : 0 ≤ setDist A B := ENNReal.toReal_nonneg

private theorem setEDist_ne_top {A B : Set H} (hA : A.Nonempty) (hB : B.Nonempty) :
    setEDist A B ≠ ⊤ :=
  let ⟨a, ha⟩ := hA; ne_top_of_le_ne_top (infEDist_ne_top hB) (iInf₂_le a ha)
private theorem setEDist_comm (A B : Set H) : setEDist A B = setEDist B A := by
  simp_rw [setEDist, Metric.infEDist]; rw [iInf₂_comm]
  exact iInf_congr fun b ↦ iInf_congr fun _ ↦ iInf_congr fun a ↦ iInf_congr fun _ ↦ edist_comm a b
/-- Symmetry of `setDist`. -/
theorem setDist_comm (A B : Set H) : setDist A B = setDist B A := by
  rw [setDist, setDist, setEDist_comm]
/-- Pointwise upper bound `setDist A B ≤ dist a b` for `a ∈ A`, `b ∈ B`. -/
theorem setDist_le_dist {A B : Set H} {a b : H} (ha : a ∈ A) (hb : b ∈ B) :
    setDist A B ≤ dist a b := by
  rw [setDist, dist_edist]
  exact ENNReal.toReal_mono (edist_ne_top a b) ((iInf₂_le a ha).trans (infEDist_le_edist_of_mem hb))
/-- Upper bound `setDist A B ≤ Metric.infDist a B` for `a ∈ A` and nonempty `B`. -/
theorem setDist_le_infDist {A B : Set H} {a : H} (ha : a ∈ A) (hB : B.Nonempty) :
    setDist A B ≤ infDist a B := ENNReal.toReal_mono (infEDist_ne_top hB) (iInf₂_le a ha)
private theorem le_setDist_iff {A B : Set H} {r : ℝ} (hA : A.Nonempty) (hB : B.Nonempty) :
    r ≤ setDist A B ↔ ∀ a ∈ A, ∀ b ∈ B, r ≤ ‖a - b‖ := by
  rw [setDist, ← ENNReal.ofReal_le_iff_le_toReal (setEDist_ne_top hA hB), setEDist]
  simp_rw [le_iInf_iff, le_infEDist, ENNReal.ofReal_le_iff_le_toReal (edist_ne_top _ _),
    ← dist_edist, dist_eq_norm]
/-- For nonempty `A, B`, `setDist A B = Metric.infDist 0 (B - A)`. -/
theorem setDist_eq_infDist_zero_sub {A B : Set H} (hA : A.Nonempty) (hB : B.Nonempty) :
    setDist A B = infDist 0 (B - A) := by
  refine le_antisymm ((le_infDist (hB.sub hA)).2 ?_) ((le_setDist_iff hA hB).2 ?_)
  · rintro x ⟨b, hb, a, ha, rfl⟩
    have hle := setDist_le_dist ha hb; rwa [dist_zero_left, norm_sub_rev, ← dist_eq_norm]
  · intro a ha b hb
    have hle := infDist_le_dist_of_mem (x := (0 : H)) (sub_mem_sub hb ha)
    rwa [dist_zero_left, norm_sub_rev] at hle
private theorem setDist_eq_zero_of_inter_nonempty {A B : Set H} (hAB : (A ∩ B).Nonempty) :
    setDist A B = 0 :=
  let ⟨x, hxA, hxB⟩ := hAB
  le_antisymm ((setDist_le_dist hxA hxB).trans_eq (dist_self x)) (setDist_nonneg A B)

/-- Left best approximation set $E = \{a \in A : \mathrm{dist}(a, B) = \mathrm{dist}(A, B)\}$. -/
def bestApproxLeft (A B : Set H) : Set H := {a ∈ A | Metric.infDist a B = setDist A B}
/-- Definitional unfolding of `bestApproxLeft`. -/
theorem bestApproxLeft_def (A B : Set H) :
    bestApproxLeft A B = {a ∈ A | Metric.infDist a B = setDist A B} := rfl
/-- Membership characterization of `bestApproxLeft`. -/
@[simp, grind =] theorem mem_bestApproxLeft_iff {A B : Set H} {a : H} :
    a ∈ bestApproxLeft A B ↔ a ∈ A ∧ Metric.infDist a B = setDist A B := Iff.rfl

/-- Right best approximation set $F = \{b \in B : \mathrm{dist}(b, A) = \mathrm{dist}(A, B)\}$. -/
def bestApproxRight (A B : Set H) : Set H := {b ∈ B | Metric.infDist b A = setDist A B}
/-- Definitional unfolding of `bestApproxRight`. -/
theorem bestApproxRight_def (A B : Set H) :
    bestApproxRight A B = {b ∈ B | Metric.infDist b A = setDist A B} := rfl
/-- Membership characterization of `bestApproxRight`. -/
@[simp, grind =] theorem mem_bestApproxRight_iff {A B : Set H} {b : H} :
    b ∈ bestApproxRight A B ↔ b ∈ B ∧ Metric.infDist b A = setDist A B := Iff.rfl

private theorem bestApproxRight_eq_bestApproxLeft_swap (A B : Set H) :
    bestApproxRight A B = bestApproxLeft B A := by ext x; simp [setDist_comm]

/-- When `A ∩ B` is nonempty and `B` is closed, `bestApproxLeft A B = A ∩ B`. -/
theorem bestApproxLeft_eq_inter_of_nonempty {A B : Set H} (hAB : (A ∩ B).Nonempty)
    (hB : IsClosed B) : bestApproxLeft A B = A ∩ B := by
  ext x
  simp only [mem_bestApproxLeft_iff, Set.mem_inter_iff, setDist_eq_zero_of_inter_nonempty hAB,
    hB.mem_iff_infDist_zero (hAB.mono Set.inter_subset_right)]

/-- When `A ∩ B` is nonempty and `A` is closed, `bestApproxRight A B = A ∩ B`. -/
theorem bestApproxRight_eq_inter_of_nonempty {A B : Set H} (hAB : (A ∩ B).Nonempty)
    (hA : IsClosed A) : bestApproxRight A B = A ∩ B := by
  rw [bestApproxRight_eq_bestApproxLeft_swap,
    bestApproxLeft_eq_inter_of_nonempty (Set.inter_comm A B ▸ hAB) hA, Set.inter_comm]

/-- For closed sets `A` and `B`, the (possibly empty) best-approximation sets
`bestApproxLeft A B` and `bestApproxRight A B` are disjoint iff `A ∩ B = ∅`. -/
theorem disjoint_bestApprox_iff_inter_eq_empty {A B : Set H}
    (hA : IsClosed A) (hB : IsClosed B) :
    Disjoint (bestApproxLeft A B) (bestApproxRight A B) ↔ A ∩ B = ∅ := by
  refine ⟨fun hdisj ↦ ?_, fun hemp ↦ Set.disjoint_iff_inter_eq_empty.2 ?_⟩
  · rcases (A ∩ B).eq_empty_or_nonempty with hemp | hne
    · exact hemp
    · have hEeq := bestApproxLeft_eq_inter_of_nonempty hne hB
      have hFeq := bestApproxRight_eq_inter_of_nonempty hne hA
      rwa [hEeq, hFeq, disjoint_self, Set.bot_eq_empty] at hdisj
  · exact Set.eq_empty_of_subset_empty (hemp ▸ fun x ⟨hxE, hxF⟩ ↦ ⟨hxE.1, hxF.1⟩)

private theorem image_add_left_eq_add_singleton (c : H) (S : Set H) : (c + ·) '' S = S + {c} := by
  ext x; simp [Set.add_singleton, add_comm]
private theorem add_singleton_add_neg_singleton (S : Set H) (c : H) : S + {c} + {-c} = S := by
  rw [add_assoc, Set.singleton_add_singleton, add_neg_cancel]; simp
private theorem sub_singleton_eq_add_neg_singleton (S : Set H) (c : H) : S - {c} = S + {-c} := by
  ext z; simp [Set.add_singleton, sub_eq_add_neg]
private theorem add_singleton_sub_singleton_comm (S : Set H) (c v : H) :
    (S + {c}) - {v} = (S - {v}) + {c} := by
  rw [sub_singleton_eq_add_neg_singleton, sub_singleton_eq_add_neg_singleton,
    add_assoc, Set.singleton_add_singleton, add_comm c (-v), ← Set.singleton_add_singleton,
    ← add_assoc]

/-- Equivariance of `Metric.infEDist` under translation `(· + c)`. -/
theorem infEDist_add_singleton (x c : H) (S : Set H) :
    Metric.infEDist (x + c) (S + {c}) = Metric.infEDist x S := by
  simpa only [Set.add_singleton] using
    Metric.infEDist_image (isometry_add_right c) (x := x) (t := S)

/-- Equivariance of `Metric.infDist` under translation `(· + c)`. -/
theorem infDist_add_singleton (x c : H) (S : Set H) :
    Metric.infDist (x + c) (S + {c}) = Metric.infDist x S := by
  simpa only [Set.add_singleton] using
    Metric.infDist_image (isometry_add_right c) (x := x) (t := S)

private theorem setDist_add_singleton (A B : Set H) (c : H) :
    setDist (A + {c}) (B + {c}) = setDist A B := by
  have hed : setEDist (A + {c}) (B + {c}) = setEDist A B := by
    simp only [setEDist]; conv_lhs => rw [Set.add_singleton, iInf_image]
    exact iInf_congr fun a ↦ iInf_congr fun _ ↦ infEDist_add_singleton a c B
  rw [setDist, setDist, hed]

/-- Equivariance of `bestApproxLeft` under simultaneous translation by `c`. -/
theorem bestApproxLeft_add_singleton (A B : Set H) (c : H) :
    bestApproxLeft (A + {c}) (B + {c}) = bestApproxLeft A B + {c} := by
  ext y; constructor
  · rintro ⟨hyA, hdist⟩; rw [Set.add_singleton, Set.mem_image] at hyA ⊢
    rcases hyA with ⟨a, ha, rfl⟩
    rw [infDist_add_singleton, setDist_add_singleton] at hdist; exact ⟨a, ⟨ha, hdist⟩, rfl⟩
  · intro hy; rw [Set.add_singleton, Set.mem_image] at hy; rcases hy with ⟨a, ⟨ha, hdist⟩, rfl⟩
    exact ⟨by rw [Set.add_singleton, Set.mem_image]; exact ⟨a, ha, rfl⟩,
      by rw [infDist_add_singleton, setDist_add_singleton]; exact hdist⟩

/-- Equivariance of `bestApproxRight` under simultaneous translation by `c`. -/
theorem bestApproxRight_add_singleton (A B : Set H) (c : H) :
    bestApproxRight (A + {c}) (B + {c}) = bestApproxRight A B + {c} := by
  rw [bestApproxRight_eq_bestApproxLeft_swap, bestApproxLeft_add_singleton,
    bestApproxRight_eq_bestApproxLeft_swap]

private theorem tendsto_infEDist_zero_iff_infDist {S : Set H} (hS : S.Nonempty) (u : ℕ → H) :
    Filter.Tendsto (fun n ↦ Metric.infEDist (u n) S) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun n ↦ Metric.infDist (u n) S) Filter.atTop (nhds 0) :=
  ⟨fun h ↦ by
      simpa only [Metric.infDist, ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h,
    fun h ↦ by
      have heq : (fun n ↦ Metric.infEDist (u n) S) =
          fun n ↦ ENNReal.ofReal (Metric.infDist (u n) S) :=
        funext fun n ↦ (ENNReal.ofReal_toReal (Metric.infEDist_ne_top hS)).symm
      rw [heq, ← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal h⟩

private theorem nonempty_of_tendsto_infEDist_zero {S : Set H} {u : ℕ → H}
    (ht : Filter.Tendsto (fun n ↦ Metric.infEDist (u n) S) Filter.atTop (nhds 0)) :
    S.Nonempty := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Metric.infEDist_empty] at ht
    exact absurd (tendsto_nhds_unique ht tendsto_const_nhds) ENNReal.zero_ne_top
  · exact hne

end SetDist

/-! ### 2. Extended Excess, Hausdorff Convergence, and Attouch–Wets Convergence -/

section SetConvergence
variable {H : Type*} [NormedAddCommGroup H]

/-- Extended excess $e(A, B) = \sup_{a \in A} \mathrm{infEDist}(a, B)$ of `A` over `B`. -/
noncomputable def setExcess (A B : Set H) : ℝ≥0∞ := ⨆ a ∈ A, Metric.infEDist a B
/-- Definitional unfolding of `setExcess`. -/
theorem setExcess_def (A B : Set H) : setExcess A B = ⨆ a ∈ A, Metric.infEDist a B := rfl
/-- The maximum of `setExcess A B` and `setExcess B A` equals `Metric.hausdorffEDist A B`. -/
theorem max_setExcess_eq_hausdorffEDist (A B : Set H) :
    max (setExcess A B) (setExcess B A) = Metric.hausdorffEDist A B := by
  rw [Metric.hausdorffEDist_def]; rfl

private theorem setExcess_le_hausdorffEDist (A B : Set H) :
    setExcess A B ≤ Metric.hausdorffEDist A B := by
  rw [← max_setExcess_eq_hausdorffEDist]; exact le_max_left _ _
private theorem setExcess_mono_left {A₁ A₂ : Set H} (h : A₁ ⊆ A₂) (B : Set H) :
    setExcess A₁ B ≤ setExcess A₂ B := iSup_le_iSup_of_subset h
private theorem setExcess_anti_right (A : Set H) {B₁ B₂ : Set H} (h : B₁ ⊆ B₂) :
    setExcess A B₂ ≤ setExcess A B₁ := iSup₂_mono fun _ _ ↦ Metric.infEDist_anti h
private theorem setExcess_self (A : Set H) : setExcess A A = 0 := by
  simp only [setExcess, ENNReal.iSup_eq_zero]; exact fun _ hx ↦ Metric.infEDist_zero_of_mem hx

private theorem edist_infDist_le_hausdorffEDist {A B : Set H} (hA : A.Nonempty) (hB : B.Nonempty)
    (x : H) : edist (Metric.infDist x A) (Metric.infDist x B) ≤ Metric.hausdorffEDist A B := by
  rw [edist_dist, Real.dist_eq, Metric.infDist, Metric.infDist]
  have h1 := Metric.infEDist_ne_top (x := x) hA; have h2 := Metric.infEDist_ne_top (x := x) hB
  rcases le_total (Metric.infEDist x B) (Metric.infEDist x A) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono h1 hle)),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h1,
      ENNReal.ofReal_toReal h2]
    exact tsub_le_iff_left.2
      ((Metric.infEDist_le_infEDist_add_hausdorffEDist (x := x) (s := B) (t := A)).trans_eq
        (by rw [Metric.hausdorffEDist_comm, add_comm]))
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono h2 hle)),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h2,
      ENNReal.ofReal_toReal h1]
    exact tsub_le_iff_left.2
      ((Metric.infEDist_le_infEDist_add_hausdorffEDist (x := x) (s := A) (t := B)).trans_eq
        (by rw [add_comm]))

private theorem iSup_edist_infDist_eq_hausdorffEDist {A B : Set H} (hA : A.Nonempty)
    (hB : B.Nonempty) :
    (⨆ x : H, edist (Metric.infDist x A) (Metric.infDist x B)) = Metric.hausdorffEDist A B := by
  refine le_antisymm (iSup_le (edist_infDist_le_hausdorffEDist hA hB))
    (Metric.hausdorffEDist_le_of_infEDist (fun a ha ↦ ?_) (fun b hb ↦ ?_))
  · have heq : Metric.infEDist a B = edist (Metric.infDist a A) (Metric.infDist a B) := by
      rw [Metric.infDist_zero_of_mem ha, edist_dist, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg Metric.infDist_nonneg, Metric.infDist,
        ENNReal.ofReal_toReal (Metric.infEDist_ne_top hB)]
    exact heq.trans_le (le_iSup (fun x : H ↦ edist (Metric.infDist x A) (Metric.infDist x B)) a)
  · have heq : Metric.infEDist b A = edist (Metric.infDist b A) (Metric.infDist b B) := by
      rw [Metric.infDist_zero_of_mem hb, edist_dist, Real.dist_eq, sub_zero,
        abs_of_nonneg Metric.infDist_nonneg, Metric.infDist,
        ENNReal.ofReal_toReal (Metric.infEDist_ne_top hA)]
    exact heq.trans_le (le_iSup (fun x : H ↦ edist (Metric.infDist x A) (Metric.infDist x B)) b)

/-- Convergence of a sequence of sets `A_seq` to `A` in the extended Hausdorff metric. -/
def HausdorffTendsto (A_seq : ℕ → Set H) (A : Set H) : Prop :=
  Tendsto (fun n ↦ hausdorffEDist (A_seq n) A) atTop (nhds 0)
/-- Definitional unfolding of `HausdorffTendsto`. -/
theorem hausdorffTendsto_def (A_seq : ℕ → Set H) (A : Set H) :
    HausdorffTendsto A_seq A = Tendsto (fun n ↦ hausdorffEDist (A_seq n) A) atTop (nhds 0) := rfl
/-- Equivalence characterization of `HausdorffTendsto`. -/
@[simp, grind =] theorem hausdorffTendsto_iff {A_seq : ℕ → Set H} {A : Set H} :
    HausdorffTendsto A_seq A ↔ Tendsto (fun n ↦ hausdorffEDist (A_seq n) A) atTop (nhds 0) :=
  Iff.rfl
/-- Characterization of Hausdorff convergence via uniform convergence of distance functions. -/
theorem hausdorffTendsto_iff_iSup_edist_infDist {A_seq : ℕ → Set H} {A : Set H}
    (hA : A.Nonempty) (hAseq : ∀ n, (A_seq n).Nonempty) :
    HausdorffTendsto A_seq A ↔
      Tendsto (fun n ↦ ⨆ x : H, edist (infDist x (A_seq n)) (infDist x A)) atTop (nhds 0) := by
  simp_rw [hausdorffTendsto_iff, fun n ↦ iSup_edist_infDist_eq_hausdorffEDist (hAseq n) hA]

/-- Localized excess $e_r(A, B) = e(A \cap r \mathbb{B}_H, B)$ of `A` over `B` at radius `r`. -/
noncomputable def boundedExcess (r : ℝ) (A B : Set H) : ℝ≥0∞ := setExcess (A ∩ closedBall 0 r) B
/-- Definitional unfolding of `boundedExcess`. -/
theorem boundedExcess_def (r : ℝ) (A B : Set H) :
    boundedExcess r A B = setExcess (A ∩ closedBall 0 r) B := rfl
/-- Localized extended Hausdorff pseudo-distance $\max\{e_r(A, B), e_r(B, A)\}$. -/
noncomputable def boundedHausdorffEDist (r : ℝ) (A B : Set H) : ℝ≥0∞ :=
  max (boundedExcess r A B) (boundedExcess r B A)
/-- Definitional unfolding of `boundedHausdorffEDist`. -/
theorem boundedHausdorffEDist_def (r : ℝ) (A B : Set H) :
    boundedHausdorffEDist r A B = max (boundedExcess r A B) (boundedExcess r B A) := rfl
/-- Real-valued localized Hausdorff pseudo-distance `(boundedHausdorffEDist r A B).toReal`. -/
noncomputable def boundedHausdorffDist (r : ℝ) (A B : Set H) : ℝ :=
  (boundedHausdorffEDist r A B).toReal
/-- Definitional unfolding of `boundedHausdorffDist`. -/
theorem boundedHausdorffDist_def (r : ℝ) (A B : Set H) :
    boundedHausdorffDist r A B = (boundedHausdorffEDist r A B).toReal := rfl
/-- For nonempty `B`, `boundedExcess r A B` is finite. -/
theorem boundedExcess_ne_top {r : ℝ} {A B : Set H} (hB : B.Nonempty) :
    boundedExcess r A B ≠ ⊤ := by
  obtain ⟨b₀, hb₀⟩ := hB
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (max r 0 + ‖b₀‖)) ENNReal.ofReal_ne_top ?_
  refine iSup₂_le fun a ⟨_, har⟩ ↦ (infEDist_le_edist_of_mem hb₀).trans ?_
  rw [mem_closedBall, dist_zero_right] at har; rw [edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal
    ((norm_sub_le a b₀).trans (add_le_add (har.trans (le_max_left r 0)) le_rfl))
/-- For nonempty `A` and `B`, `boundedHausdorffEDist r A B` is finite. -/
theorem boundedHausdorffEDist_ne_top {r : ℝ} {A B : Set H} (hA : A.Nonempty) (hB : B.Nonempty) :
    boundedHausdorffEDist r A B ≠ ⊤ := by
  rw [boundedHausdorffEDist]
  rcases max_choice (boundedExcess r A B) (boundedExcess r B A) with h | h <;> rw [h]
  · exact boundedExcess_ne_top hB
  · exact boundedExcess_ne_top hA

private theorem boundedHausdorffEDist_comm (r : ℝ) (A B : Set H) :
    boundedHausdorffEDist r A B = boundedHausdorffEDist r B A := max_comm _ _
private theorem boundedHausdorffEDist_self (r : ℝ) (A : Set H) :
    boundedHausdorffEDist r A A = 0 := by
  have hex : boundedExcess r A A = 0 :=
    nonpos_iff_eq_zero.1 ((setExcess_mono_left inter_subset_left A).trans_eq (setExcess_self A))
  simp [boundedHausdorffEDist, hex]
private theorem boundedHausdorffEDist_le_hausdorffEDist (r : ℝ) (A B : Set H) :
    boundedHausdorffEDist r A B ≤ hausdorffEDist A B := by
  rw [boundedHausdorffEDist, ← max_setExcess_eq_hausdorffEDist]
  exact max_le_max (setExcess_mono_left inter_subset_left B)
    (setExcess_mono_left inter_subset_left A)

/-- Attouch–Wets convergence of a sequence of sets `A_seq` to `A`. -/
def AttouchWetsTendsto (A_seq : ℕ → Set H) (A : Set H) : Prop :=
  ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ boundedHausdorffEDist r (A_seq n) A) atTop (nhds 0)
/-- Definitional unfolding of `AttouchWetsTendsto`. -/
theorem attouchWetsTendsto_def (A_seq : ℕ → Set H) (A : Set H) :
    AttouchWetsTendsto A_seq A =
      (∀ r : ℝ, 0 < r → Tendsto (fun n ↦ boundedHausdorffEDist r (A_seq n) A) atTop (nhds 0)) := rfl
/-- Equivalence characterization of `AttouchWetsTendsto`. -/
@[simp, grind =] theorem attouchWetsTendsto_iff {A_seq : ℕ → Set H} {A : Set H} :
    AttouchWetsTendsto A_seq A ↔
      ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ boundedHausdorffEDist r (A_seq n) A) atTop (nhds 0) :=
  Iff.rfl
private theorem attouchWetsTendsto_const (A : Set H) : AttouchWetsTendsto (fun _ ↦ A) A := by
  intro _ _; simp [boundedHausdorffEDist_self]
/-- Equivalence of `AttouchWetsTendsto` with real `boundedHausdorffDist` convergence for nonempty
sets. -/
theorem attouchWetsTendsto_iff_boundedHausdorffDist {A_seq : ℕ → Set H} {A : Set H}
    (hA : A.Nonempty) (hAseq : ∀ n, (A_seq n).Nonempty) :
    AttouchWetsTendsto A_seq A ↔
      ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ boundedHausdorffDist r (A_seq n) A) atTop (nhds 0) :=
  forall₂_congr fun r _ ↦ ⟨fun h ↦ by
      simpa only [boundedHausdorffDist, ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h,
    fun h ↦ by
      have heq : (fun n ↦ boundedHausdorffEDist r (A_seq n) A) =
          fun n ↦ ENNReal.ofReal (boundedHausdorffDist r (A_seq n) A) :=
        funext fun n ↦ (ENNReal.ofReal_toReal (boundedHausdorffEDist_ne_top (hAseq n) hA)).symm
      rw [heq, ← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal h⟩
/-- Hausdorff convergence implies Attouch–Wets convergence. -/
theorem HausdorffTendsto.attouchWetsTendsto {A_seq : ℕ → Set H} {A : Set H}
    (h : HausdorffTendsto A_seq A) : AttouchWetsTendsto A_seq A := fun r _ ↦
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le)
    fun n ↦ boundedHausdorffEDist_le_hausdorffEDist r (A_seq n) A

private theorem bddAbove_abs_infDist_sub_closedBall (A B : Set H) (r : ℝ) :
    BddAbove
      ((fun x ↦ |Metric.infDist x A - Metric.infDist x B|) '' Metric.closedBall (0 : H) r) := by
  refine ⟨|Metric.infDist (0 : H) A - Metric.infDist (0 : H) B| + 2 * max r 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hA1 := Metric.infDist_le_infDist_add_dist (x := x) (y := 0) (s := A)
  have hA2 := Metric.infDist_le_infDist_add_dist (x := 0) (y := x) (s := A)
  have hB1 := Metric.infDist_le_infDist_add_dist (x := x) (y := 0) (s := B)
  have hB2 := Metric.infDist_le_infDist_add_dist (x := 0) (y := x) (s := B)
  rw [dist_zero_right] at hA1 hB1; rw [dist_zero_left] at hA2 hB2
  have hxr : ‖x‖ ≤ max r 0 := hx.trans (le_max_left r 0)
  rcases abs_cases (Metric.infDist x A - Metric.infDist x B) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (Metric.infDist (0 : H) A - Metric.infDist (0 : H) B) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith

private theorem infDist_le_infDist_add_toReal_boundedExcess {P Q : Set H} {x : H} {r M : ℝ}
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hM : Metric.infDist 0 P ≤ M)
    (hx : x ∈ Metric.closedBall (0 : H) r) :
    Metric.infDist x Q ≤ Metric.infDist x P + (boundedExcess (2 * r + M + 1) P Q).toReal := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := 0) (s := P)
  rw [dist_zero_right] at h1; refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  obtain ⟨y, hyP, hyd⟩ := (Metric.infDist_lt_iff hP).1
    (lt_add_of_pos_right (Metric.infDist x P) (lt_min (half_pos hδ) zero_lt_one))
  have hyR : y ∈ P ∩ Metric.closedBall 0 (2 * r + M + 1) := by
    refine ⟨hyP, Metric.mem_closedBall.2 ?_⟩; rw [dist_zero_right]
    have hyn : ‖y‖ ≤ ‖x‖ + dist x y := by rw [dist_comm, dist_eq_norm]; exact norm_le_insert' y x
    linarith [hyd.trans_le (add_le_add_right (min_le_right _ _) _)]
  have hyQ : Metric.infDist y Q ≤ (boundedExcess (2 * r + M + 1) P Q).toReal :=
    ENNReal.toReal_mono (boundedExcess_ne_top hQ)
      (le_iSup₂ (f := fun z (_ : z ∈ P ∩ Metric.closedBall 0 (2 * r + M + 1)) ↦
        Metric.infEDist z Q) y hyR)
  linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Q),
    hyd.trans_le (add_le_add_right (min_le_left _ _) _)]

/-- Characterization of Attouch–Wets convergence via uniform convergence of distance functions on
closed balls. -/
theorem attouchWetsTendsto_iff_uniform_infDist_closedBall {A_seq : ℕ → Set H} {A : Set H}
    (hA : A.Nonempty) (hAseq : ∀ n, (A_seq n).Nonempty) :
    AttouchWetsTendsto A_seq A ↔
      ∀ r : ℝ, 0 < r → Tendsto (fun n ↦
        sSup ((fun x ↦ |infDist x (A_seq n) - infDist x A|) '' closedBall (0 : H) r))
          atTop (nhds 0) := by
  rw [attouchWetsTendsto_iff_boundedHausdorffDist hA hAseq]
  refine ⟨fun hAW r hr ↦ ?_, fun hunif r hr ↦ ?_⟩
  · obtain ⟨a₀, ha₀⟩ := hA; have hA' : A.Nonempty := ⟨a₀, ha₀⟩
    let M : ℝ := ‖a₀‖ + 1; let R : ℝ := 2 * r + M + 1
    have hR := hAW R (by positivity); rw [Metric.tendsto_atTop] at hR ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hR (min (ε / 2) 1) (lt_min (half_pos hε) zero_lt_one)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hbd_nn : 0 ≤ boundedHausdorffDist R (A_seq n) A := ENNReal.toReal_nonneg
    have hbd_lt : boundedHausdorffDist R (A_seq n) A < min (ε / 2) 1 := by
      have hdist := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hbd_nn] at hdist
    have hfin := boundedHausdorffEDist_ne_top (hAseq n) hA' (r := R)
    have hex1_le : (boundedExcess R (A_seq n) A).toReal ≤ boundedHausdorffDist R (A_seq n) A :=
      ENNReal.toReal_mono hfin (le_max_left _ _)
    have hex2_le : (boundedExcess R A (A_seq n)).toReal ≤ boundedHausdorffDist R (A_seq n) A :=
      ENNReal.toReal_mono hfin (le_max_right _ _)
    have hMA : infDist (0 : H) A ≤ M := by
      have hle : infDist (0 : H) A ≤ ‖a₀‖ := by
        simpa [dist_zero_left] using infDist_le_dist_of_mem (x := (0 : H)) ha₀
      dsimp [M]; linarith
    have hMAseq : infDist (0 : H) (A_seq n) ≤ M := by
      have ha₀R : a₀ ∈ A ∩ closedBall 0 R :=
        ⟨ha₀, mem_closedBall.2 (by rw [dist_zero_right]; dsimp [R, M]; linarith)⟩
      have h1 : infDist a₀ (A_seq n) ≤ (boundedExcess R A (A_seq n)).toReal :=
        ENNReal.toReal_mono (boundedExcess_ne_top (hAseq n))
          (le_iSup₂ (f := fun z (_ : z ∈ A ∩ closedBall 0 R) ↦ infEDist z (A_seq n)) a₀ ha₀R)
      have h2 := infDist_le_infDist_add_dist (x := (0 : H)) (y := a₀) (s := A_seq n)
      rw [dist_zero_left] at h2; dsimp [M]; linarith [hbd_lt.trans_le (min_le_right _ _)]
    have hne0 : (closedBall (0 : H) r).Nonempty := ⟨0, mem_closedBall_self hr.le⟩
    have hsSup_nn : 0 ≤ sSup ((fun x ↦ |infDist x (A_seq n) - infDist x A|) ''
        closedBall (0 : H) r) :=
      le_csSup_of_le (bddAbove_abs_infDist_sub_closedBall (A_seq n) A r)
        ⟨0, mem_closedBall_self hr.le, rfl⟩ (abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsSup_nn]
    have hsSup_le : sSup ((fun x ↦ |infDist x (A_seq n) - infDist x A|) ''
        closedBall (0 : H) r) ≤ boundedHausdorffDist R (A_seq n) A := by
      refine csSup_le (hne0.image _) ?_; rintro _ ⟨x, hx, rfl⟩; refine abs_sub_le_iff.2 ⟨?_, ?_⟩
      · linarith [infDist_le_infDist_add_toReal_boundedExcess hA' (hAseq n) hMA hx]
      · linarith [infDist_le_infDist_add_toReal_boundedExcess (hAseq n) hA' hMAseq hx]
    linarith [hbd_lt.trans_le (min_le_left _ _)]
  · have h_unif_r := hunif r hr; rw [Metric.tendsto_atTop] at h_unif_r ⊢
    intro ε hε; obtain ⟨N, hN⟩ := h_unif_r (ε / 2) (half_pos hε); refine ⟨N, fun n hn ↦ ?_⟩
    have hsSup_nn : 0 ≤ sSup ((fun x ↦ |infDist x (A_seq n) - infDist x A|) ''
        closedBall (0 : H) r) :=
      le_csSup_of_le (bddAbove_abs_infDist_sub_closedBall (A_seq n) A r)
        ⟨0, mem_closedBall_self hr.le, rfl⟩ (abs_nonneg _)
    have hsSup_lt : sSup ((fun x ↦ |infDist x (A_seq n) - infDist x A|) ''
        closedBall (0 : H) r) < ε / 2 := by
      have hdist := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hsSup_nn] at hdist
    have hbd_nn : 0 ≤ boundedHausdorffDist r (A_seq n) A := ENNReal.toReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hbd_nn]
    have hside : ∀ P Q : Set H, Q.Nonempty →
        (∀ x, |infDist x P - infDist x Q| = |infDist x (A_seq n) - infDist x A|) →
        boundedExcess r P Q ≤ ENNReal.ofReal (ε / 2) := fun P Q hQ hsym ↦
      iSup₂_le fun x ⟨hxP, hxr⟩ ↦ by
        rw [← ENNReal.toReal_le_toReal (infEDist_ne_top hQ) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (half_pos hε).le, ← Metric.infDist]
        have hm : |infDist x (A_seq n) - infDist x A| ≤
            sSup ((fun z ↦ |infDist z (A_seq n) - infDist z A|) '' closedBall (0 : H) r) :=
          le_csSup (bddAbove_abs_infDist_sub_closedBall (A_seq n) A r) ⟨x, hxr, rfl⟩
        rw [← hsym x, infDist_zero_of_mem hxP, zero_sub, abs_neg,
          abs_of_nonneg infDist_nonneg] at hm
        exact hm.trans hsSup_lt.le
    have hbd_le : boundedHausdorffEDist r (A_seq n) A ≤ ENNReal.ofReal (ε / 2) :=
      max_le (hside (A_seq n) A hA fun _ ↦ rfl)
        (hside A (A_seq n) (hAseq n) fun _ ↦ abs_sub_comm _ _)
    have htoReal_le : boundedHausdorffDist r (A_seq n) A ≤ ε / 2 := by
      simpa [boundedHausdorffDist, ENNReal.toReal_ofReal (half_pos hε).le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd_le
    linarith

/-- Exhaustion bound: if `r_seq n → +∞` and
`hausdorffEDist (A ∩ closedBall 0 (r_seq n)) (A_seq n) ≤ ENNReal.ofReal (δ_seq n)`, then eventually
`boundedHausdorffEDist r A (A_seq n) ≤ ENNReal.ofReal (δ_seq n)`. -/
theorem eventually_boundedHausdorffEDist_le_of_hausdorffEDist_inter_closedBall_le
    {A : Set H} {A_seq : ℕ → Set H} {r_seq δ_seq : ℕ → ℝ} (hr_top : Tendsto r_seq atTop atTop)
    (hhaus : ∀ n, hausdorffEDist (A ∩ closedBall 0 (r_seq n)) (A_seq n) ≤ ENNReal.ofReal (δ_seq n))
    (r : ℝ) :
    ∀ᶠ n in atTop, boundedHausdorffEDist r A (A_seq n) ≤ ENNReal.ofReal (δ_seq n) := by
  filter_upwards [hr_top.eventually_ge_atTop r] with n hrn
  refine max_le ((setExcess_mono_left
      (inter_subset_inter_right A (closedBall_subset_closedBall hrn)) _).trans
      ((setExcess_le_hausdorffEDist _ _).trans (hhaus n))) ?_
  calc boundedExcess r (A_seq n) A
      ≤ setExcess (A_seq n) A := setExcess_mono_left inter_subset_left A
    _ ≤ setExcess (A_seq n) (A ∩ closedBall 0 (r_seq n)) :=
        setExcess_anti_right (A_seq n) inter_subset_left
    _ ≤ hausdorffEDist (A ∩ closedBall 0 (r_seq n)) (A_seq n) := by
        rw [hausdorffEDist_comm]; exact setExcess_le_hausdorffEDist _ _
    _ ≤ ENNReal.ofReal (δ_seq n) := hhaus n

/-- Attouch–Wets convergence from Hausdorff approximation of ball intersections
`A ∩ closedBall 0 (r_seq n)` with `r_seq n → +∞` and `δ_seq n → 0`. -/
theorem attouchWetsTendsto_of_hausdorffEDist_inter_closedBall_le
    {A : Set H} {A_seq : ℕ → Set H} {r_seq δ_seq : ℕ → ℝ} (hr_top : Tendsto r_seq atTop atTop)
    (hδ_zero : Tendsto δ_seq atTop (nhds 0))
    (hhaus : ∀ n,
      hausdorffEDist (A ∩ closedBall 0 (r_seq n)) (A_seq n) ≤ ENNReal.ofReal (δ_seq n)) :
    AttouchWetsTendsto A_seq A := by
  intro r _
  have h0 : Tendsto (fun n ↦ ENNReal.ofReal (δ_seq n)) atTop (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal hδ_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards
    [eventually_boundedHausdorffEDist_le_of_hausdorffEDist_inter_closedBall_le hr_top hhaus r]
    with n hn
  rwa [boundedHausdorffEDist_comm]

private theorem attouchWetsTendsto_add_singleton {A_seq : ℕ → Set H} {A : Set H}
    (h : AttouchWetsTendsto A_seq A) (c : H) :
    AttouchWetsTendsto (fun n ↦ A_seq n + {c}) (A + {c}) := by
  intro r hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (r + ‖c‖) (by positivity)) (fun _ ↦ bot_le) fun n ↦ ?_
  have hsub : ∀ S T : Set H,
      boundedExcess r (S + {c}) (T + {c}) ≤ boundedExcess (r + ‖c‖) S T := fun S T ↦
    iSup₂_le fun y ⟨hyS, hyr⟩ ↦ by
      rw [Set.add_singleton, mem_image] at hyS; obtain ⟨s, hs, rfl⟩ := hyS
      rw [mem_closedBall, dist_zero_right] at hyr
      have hsc : ‖s‖ ≤ ‖s + c‖ + ‖c‖ := by simpa using norm_sub_le (s + c) c
      have hsR : s ∈ S ∩ closedBall 0 (r + ‖c‖) :=
        ⟨hs, mem_closedBall.2 (by rw [dist_zero_right]; linarith)⟩
      rw [infEDist_add_singleton]
      exact le_iSup₂ (f := fun z (_ : z ∈ S ∩ closedBall 0 (r + ‖c‖)) ↦ infEDist z T) s hsR
  exact max_le_max (hsub (A_seq n) A) (hsub A (A_seq n))
/-- Translation invariance equivalence for `AttouchWetsTendsto`. -/
theorem attouchWetsTendsto_add_singleton_iff {A_seq : ℕ → Set H} {A : Set H} (c : H) :
    AttouchWetsTendsto (fun n ↦ A_seq n + {c}) (A + {c}) ↔ AttouchWetsTendsto A_seq A :=
  ⟨fun h ↦ by
      simpa only [add_singleton_add_neg_singleton] using attouchWetsTendsto_add_singleton h (-c),
    fun h ↦ attouchWetsTendsto_add_singleton h c⟩

end SetConvergence

/-! ### 3. Metric Projections, Alternating Projections, and Displacement Vector -/

section InnerProductHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem nonempty_hyperplane {u : H} (hu : u ≠ 0) (α : ℝ) : {y : H | ⟪u, y⟫ = α}.Nonempty :=
  ⟨(α / ‖u‖ ^ 2) • u, by
    change ⟪u, (α / ‖u‖ ^ 2) • u⟫ = α
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ α (pow_pos (norm_pos_iff.2 hu) 2).ne']⟩
private theorem isClosed_hyperplane (u : H) (α : ℝ) : IsClosed {y : H | ⟪u, y⟫ = α} :=
  isClosed_eq (continuous_const.inner continuous_id) continuous_const
private theorem convex_hyperplane (u : H) (α : ℝ) : Convex ℝ {y : H | ⟪u, y⟫ = α} :=
  fun x hx y hy a b _ _ hab ↦ by
    change ⟪u, x⟫ = α at hx; change ⟪u, y⟫ = α at hy; change ⟪u, a • x + b • y⟫ = α
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy]
    calc a * α + b * α = (a + b) * α := by ring
      _ = α := by rw [hab, one_mul]
private theorem nonempty_halfSpace_le {u : H} (hu : u ≠ 0) (α : ℝ) :
    {y : H | ⟪u, y⟫ ≤ α}.Nonempty := let ⟨y, hy⟩ := nonempty_hyperplane hu α; ⟨y, le_of_eq hy⟩
private theorem isClosed_halfSpace_le (u : H) (α : ℝ) : IsClosed {y : H | ⟪u, y⟫ ≤ α} :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const
private theorem convex_halfSpace_le (u : H) (α : ℝ) : Convex ℝ {y : H | ⟪u, y⟫ ≤ α} :=
  fun x hx y hy a b ha hb hab ↦ by
    change ⟪u, x⟫ ≤ α at hx; change ⟪u, y⟫ ≤ α at hy; change ⟪u, a • x + b • y⟫ ≤ α
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * ⟪u, x⟫ + b * ⟪u, y⟫ ≤ a * α + b * α :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * α := by ring
      _ = α := by rw [hab, one_mul]
private theorem eq_of_mem_direction_and_sub_mem_orthogonal {V : Submodule ℝ H} {v w₁ w₂ : H}
    (hw₁ : w₁ ∈ V) (hw₂ : w₂ ∈ V) (h₁ : v - w₁ ∈ Vᗮ) (h₂ : v - w₂ ∈ Vᗮ) : w₁ = w₂ := by
  have horth : w₁ - w₂ ∈ Vᗮ := by
    have heq : w₁ - w₂ = (v - w₂) - (v - w₁) := by abel
    rw [heq]; exact Vᗮ.sub_mem h₂ h₁
  exact sub_eq_zero.1
    (inner_self_eq_zero.1 ((Submodule.mem_orthogonal' V (w₁ - w₂)).1 horth _ (V.sub_mem hw₁ hw₂)))
private theorem infDist_line_combo_le {S : Set H} (hS : S.Nonempty) (hconv : Convex ℝ S)
    {e x : H} (he : e ∈ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Metric.infDist ((1 - t) • e + t • x) S ≤ Metric.infDist x S := by
  rw [Metric.le_infDist hS]; intro s hs
  refine (Metric.infDist_le_dist_of_mem (hconv he hs (sub_nonneg.2 ht1) ht0 (by ring))).trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : (1 - t) • e + t • x - ((1 - t) • e + t • s) = t • (x - s) := by rw [smul_sub]; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg ht0]
  exact mul_le_of_le_one_left (norm_nonneg _) ht1
private theorem isClosedConvex_add_singleton {S : Set H}
    (h : S.Nonempty ∧ IsClosed S ∧ Convex ℝ S) (c : H) :
    (S + {c}).Nonempty ∧ IsClosed (S + {c}) ∧ Convex ℝ (S + {c}) :=
  ⟨h.1.add (Set.singleton_nonempty c), h.2.1.add_right_of_isCompact isCompact_singleton,
    h.2.2.add (convex_singleton c)⟩

end InnerProductHelpers

section MetricProjAndAltProj
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Totalized metric projection onto `C : Set H` in a real Hilbert space: maps `x` to its unique
nearest point in `C` when `C` is nonempty, closed, and convex, and to `x` otherwise. -/
noncomputable def metricProj (C : Set H) (x : H) : H := by
  classical
  exact if h : C.Nonempty ∧ IsClosed C ∧ Convex ℝ C then
    (VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex
      h.1 h.2.1 h.2.2 x).exists.choose
  else x

private theorem metricProj_of_not {C : Set H} (h : ¬(C.Nonempty ∧ IsClosed C ∧ Convex ℝ C))
    (x : H) : metricProj C x = x := by unfold metricProj; split_ifs; rfl

/-- When `C` is nonempty, closed, and convex, `metricProj C x` belongs to `nearestPts C x`. -/
theorem metricProj_mem_nearestPts {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (x : H) : metricProj C x ∈ VariationalAnalysis.nearestPts C x := by
  unfold metricProj; split_ifs with h
  · exact (VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex
      h.1 h.2.1 h.2.2 x).exists.choose_spec
  · exact absurd ⟨hCne, hCcl, hCconv⟩ h

/-- `metricProj C` is a metric projection selector onto any nonempty closed convex `C`. -/
theorem isMetricProj_metricProj {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) : VariationalAnalysis.IsMetricProj C (metricProj C) :=
  fun x ↦ metricProj_mem_nearestPts hCne hCcl hCconv x
/-- `metricProj C x ∈ C` for nonempty closed convex `C`. -/
theorem metricProj_mem {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (x : H) : metricProj C x ∈ C :=
  (isMetricProj_metricProj hCne hCcl hCconv).apply_mem x
/-- `dist x (metricProj C x) = Metric.infDist x C` for nonempty closed convex `C`. -/
theorem dist_metricProj_eq_infDist {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (x : H) : dist x (metricProj C x) = Metric.infDist x C :=
  (isMetricProj_metricProj hCne hCcl hCconv).dist_eq_infDist x
/-- `‖x - metricProj C x‖ = Metric.infDist x C` for nonempty closed convex `C`. -/
theorem norm_sub_metricProj_eq_infDist {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (x : H) : ‖x - metricProj C x‖ = Metric.infDist x C := by
  rw [← dist_eq_norm, dist_metricProj_eq_infDist hCne hCcl hCconv]

/-- Variational inequality characterization of `metricProj C x₀`. -/
theorem eq_metricProj_iff_inner_le_zero {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {x₀ c₀ : H} :
    c₀ = metricProj C x₀ ↔ c₀ ∈ C ∧ ∀ c ∈ C, ⟪x₀ - c₀, c - c₀⟫ ≤ 0 := by
  rw [← VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex hCconv]
  exact ⟨fun h ↦ h ▸ metricProj_mem_nearestPts hCne hCcl hCconv x₀, fun hc₀ ↦
    VariationalAnalysis.subsingleton_nearestPts_of_convex hCconv x₀ hc₀
      (metricProj_mem_nearestPts hCne hCcl hCconv x₀)⟩

/-- Any point `x ∈ C` is fixed by `metricProj C`. -/
theorem metricProj_eq_self_of_mem {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {x : H} (hx : x ∈ C) : metricProj C x = x :=
  (isMetricProj_metricProj hCne hCcl hCconv).apply_eq_self_of_mem hx
/-- Idempotency of `metricProj C` on nonempty closed convex `C`. -/
theorem metricProj_idem {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (x : H) : metricProj C (metricProj C x) = metricProj C x :=
  (isMetricProj_metricProj hCne hCcl hCconv).idempotent x
/-- Firm nonexpansiveness of `metricProj C` on nonempty closed convex `C`. -/
theorem isFirmlyNonexpansive_metricProj {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) : IsFirmlyNonexpansive (metricProj C) :=
  (isMetricProj_metricProj hCne hCcl hCconv).isFirmlyNonexpansive_of_convex hCconv
/-- `1`-Lipschitz continuity of `metricProj C` on nonempty closed convex `C`. -/
theorem lipschitzWith_one_metricProj {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) : LipschitzWith 1 (metricProj C) :=
  (isMetricProj_metricProj hCne hCcl hCconv).lipschitzWith_one_of_convex hCconv
/-- Nonexpansiveness bound `‖metricProj C x - metricProj C y‖ ≤ ‖x - y‖`. -/
theorem norm_metricProj_sub_le {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (x y : H) : ‖metricProj C x - metricProj C y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_metricProj hCne hCcl hCconv).dist_le_mul x y
/-- Firm nonexpansiveness inequality for `metricProj C`. -/
theorem norm_metricProj_sub_sq_add_le {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (x y : H) :
    ‖metricProj C x - metricProj C y‖ ^ 2 +
      ‖(x - metricProj C x) - (y - metricProj C y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  isFirmlyNonexpansive_metricProj hCne hCcl hCconv x y

/-- Equivariance of `metricProj` under right translation `C + {p}`. -/
theorem metricProj_add_singleton (C : Set H) (p x : H) :
    metricProj (C + {p}) (x + p) = metricProj C x + p := by
  have hiff : ((C + {p}).Nonempty ∧ IsClosed (C + {p}) ∧ Convex ℝ (C + {p})) ↔
      (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C) :=
    ⟨fun h ↦ add_singleton_add_neg_singleton C p ▸ isClosedConvex_add_singleton h (-p),
      fun h ↦ isClosedConvex_add_singleton h p⟩
  by_cases hC : C.Nonempty ∧ IsClosed C ∧ Convex ℝ C
  · obtain ⟨hne', hcl', hcv'⟩ := hiff.2 hC; obtain ⟨hne, hcl, hcv⟩ := hC; symm
    refine (eq_metricProj_iff_inner_le_zero hne' hcl' hcv').2
      ⟨Set.add_mem_add (metricProj_mem hne hcl hcv x) (Set.mem_singleton p), fun z hz ↦ ?_⟩
    rw [Set.add_singleton, Set.mem_image] at hz; obtain ⟨c, hc, rfl⟩ := hz
    have h1 : x + p - (metricProj C x + p) = x - metricProj C x := by abel
    have h2 : c + p - (metricProj C x + p) = c - metricProj C x := by abel
    rw [h1, h2]; exact ((eq_metricProj_iff_inner_le_zero hne hcl hcv).1 rfl).2 c hc
  · rw [metricProj_of_not (mt hiff.1 hC), metricProj_of_not hC]
/-- Equivariance of `metricProj` under subtraction `C - {p}`. -/
theorem metricProj_sub_singleton (C : Set H) (p x : H) :
    metricProj (C - {p}) (x - p) = metricProj C x - p := by
  rw [sub_singleton_eq_add_neg_singleton, sub_eq_add_neg, sub_eq_add_neg, metricProj_add_singleton]
/-- Equivariance of `metricProj` under left translation `(p + ·) '' C`. -/
theorem metricProj_vadd (C : Set H) (p x : H) :
    metricProj ((p + ·) '' C) (p + x) = p + metricProj C x := by
  rw [image_add_left_eq_add_singleton, add_comm p x, metricProj_add_singleton, add_comm]

/-- Closed-form formula for the metric projection onto `{y : H | ⟪u, y⟫ = α}` (`u ≠ 0`). -/
theorem metricProj_hyperplane {u : H} (hu : u ≠ 0) (α : ℝ) (x : H) :
    metricProj {y : H | ⟪u, y⟫ = α} x = x - ((⟪u, x⟫ - α) / ‖u‖ ^ 2) • u := by
  symm; have hnorm : ‖u‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.2 hu) 2).ne'
  have hp_mem : ⟪u, x - ((⟪u, x⟫ - α) / ‖u‖ ^ 2) • u⟫ = α := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm, sub_sub_cancel]
  refine (eq_metricProj_iff_inner_le_zero (nonempty_hyperplane hu α) (isClosed_hyperplane u α)
    (convex_hyperplane u α)).2 ⟨hp_mem, fun c hc ↦ ?_⟩
  change ⟪u, c⟫ = α at hc
  have hres : x - (x - ((⟪u, x⟫ - α) / ‖u‖ ^ 2) • u) = ((⟪u, x⟫ - α) / ‖u‖ ^ 2) • u := by abel
  rw [hres, real_inner_smul_left, inner_sub_right, hc, hp_mem, sub_self, mul_zero]

/-- Closed-form formula for the metric projection onto `{y : H | ⟪u, y⟫ ≤ α}` (`u ≠ 0`). -/
theorem metricProj_halfSpace_le {u : H} (hu : u ≠ 0) (α : ℝ) (x : H) :
    metricProj {y : H | ⟪u, y⟫ ≤ α} x =
      if ⟪u, x⟫ ≤ α then x else x - ((⟪u, x⟫ - α) / ‖u‖ ^ 2) • u := by
  split_ifs with hx
  · exact metricProj_eq_self_of_mem (nonempty_halfSpace_le hu α) (isClosed_halfSpace_le u α)
      (convex_halfSpace_le u α) hx
  · symm; have hnorm : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
    have hp_eq : ⟪u, x - ((⟪u, x⟫ - α) / ‖u‖ ^ 2) • u⟫ = α := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hnorm.ne', sub_sub_cancel]
    refine (eq_metricProj_iff_inner_le_zero (nonempty_halfSpace_le hu α)
      (isClosed_halfSpace_le u α) (convex_halfSpace_le u α)).2 ⟨hp_eq.le, fun c hc ↦ ?_⟩
    change ⟪u, c⟫ ≤ α at hc
    have hres : x - (x - ((⟪u, x⟫ - α) / ‖u‖ ^ 2) • u) = ((⟪u, x⟫ - α) / ‖u‖ ^ 2) • u := by abel
    rw [hres, real_inner_smul_left, inner_sub_right, hp_eq]
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (sub_nonneg.2 (not_le.1 hx).le) hnorm.le) (sub_nonpos.2 hc)

/-- Closed-form formula for the metric projection onto `{y : H | α ≤ ⟪u, y⟫}` (`u ≠ 0`). -/
theorem metricProj_halfSpace_ge {u : H} (hu : u ≠ 0) (α : ℝ) (x : H) :
    metricProj {y : H | α ≤ ⟪u, y⟫} x =
      if α ≤ ⟪u, x⟫ then x else x + ((α - ⟪u, x⟫) / ‖u‖ ^ 2) • u := by
  have heq : {y : H | α ≤ ⟪u, y⟫} = {y : H | ⟪-u, y⟫ ≤ -α} := by
    ext y; change α ≤ ⟪u, y⟫ ↔ ⟪-u, y⟫ ≤ -α; rw [inner_neg_left, neg_le_neg_iff]
  have hcond : (⟪-u, x⟫ ≤ -α) ↔ (α ≤ ⟪u, x⟫) := by rw [inner_neg_left, neg_le_neg_iff]
  rw [heq, metricProj_halfSpace_le (neg_ne_zero.2 hu) (-α) x]; simp only [hcond]; split_ifs
  · rfl
  · rw [inner_neg_left, norm_neg, smul_neg, sub_neg_eq_add]; congr 2; ring

private theorem metricProj_sub_zero_mem_and_orth (S : AffineSubspace ℝ H)
    (hSne : (S : Set H).Nonempty) (hScl : IsClosed (S : Set H)) (x : H) :
    metricProj (S : Set H) x - metricProj (S : Set H) 0 ∈ S.direction ∧
      x - (metricProj (S : Set H) x - metricProj (S : Set H) 0) ∈ S.directionᗮ := by
  have hP := isMetricProj_metricProj hSne hScl S.convex
  refine ⟨AffineSubspace.vsub_mem_direction (hP.apply_mem x) (hP.apply_mem 0), ?_⟩
  have heq : x - (metricProj (S : Set H) x - metricProj (S : Set H) 0) =
      (x - metricProj (S : Set H) x) - (0 - metricProj (S : Set H) 0) := by abel
  rw [heq]
  exact S.directionᗮ.sub_mem (hP.sub_mem_direction_orthogonal x) (hP.sub_mem_direction_orthogonal 0)

/-- Bundled `AffineMap` structure on `metricProj (S : Set H)` for any nonempty closed affine
subspace `S : AffineSubspace ℝ H`. -/
noncomputable def metricProjAffineMap (S : AffineSubspace ℝ H) (hSne : (S : Set H).Nonempty)
    (hScl : IsClosed (S : Set H)) : H →ᵃ[ℝ] H where
  toFun := metricProj (S : Set H)
  linear :=
    { toFun := fun v ↦ metricProj (S : Set H) v - metricProj (S : Set H) 0
      map_add' := fun u v ↦ by
        have hu := metricProj_sub_zero_mem_and_orth S hSne hScl u
        have hv := metricProj_sub_zero_mem_and_orth S hSne hScl v
        have huv := metricProj_sub_zero_mem_and_orth S hSne hScl (u + v)
        refine eq_of_mem_direction_and_sub_mem_orthogonal huv.1 (S.direction.add_mem hu.1 hv.1)
          huv.2 ?_
        have heq : u + v - (metricProj (S : Set H) u - metricProj (S : Set H) 0 +
            (metricProj (S : Set H) v - metricProj (S : Set H) 0)) =
            (u - (metricProj (S : Set H) u - metricProj (S : Set H) 0)) +
            (v - (metricProj (S : Set H) v - metricProj (S : Set H) 0)) := by abel
        rw [heq]; exact S.directionᗮ.add_mem hu.2 hv.2
      map_smul' := fun c v ↦ by
        have hv := metricProj_sub_zero_mem_and_orth S hSne hScl v
        have hcv := metricProj_sub_zero_mem_and_orth S hSne hScl (c • v)
        dsimp only [RingHom.id_apply]
        refine eq_of_mem_direction_and_sub_mem_orthogonal hcv.1 (S.direction.smul_mem c hv.1)
          hcv.2 ?_
        rw [← smul_sub]; exact S.directionᗮ.smul_mem c hv.2 }
  map_vadd' p v := by
    have hP := isMetricProj_metricProj hSne hScl S.convex
    have hv := metricProj_sub_zero_mem_and_orth S hSne hScl v
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, vadd_eq_add]
    have hmem : (metricProj (S : Set H) v - metricProj (S : Set H) 0) +
        metricProj (S : Set H) p ∈ (S : Set H) :=
      AffineSubspace.vadd_mem_of_mem_direction hv.1 (hP.apply_mem p)
    symm; refine (eq_metricProj_iff_inner_le_zero hSne hScl S.convex).2 ⟨hmem, fun z hz ↦ ?_⟩
    have horth : v + p - ((metricProj (S : Set H) v - metricProj (S : Set H) 0) +
        metricProj (S : Set H) p) ∈ S.directionᗮ := by
      have heq : v + p - ((metricProj (S : Set H) v - metricProj (S : Set H) 0) +
          metricProj (S : Set H) p) =
          (v - (metricProj (S : Set H) v - metricProj (S : Set H) 0)) +
          (p - metricProj (S : Set H) p) := by abel
      rw [heq]; exact S.directionᗮ.add_mem hv.2 (hP.sub_mem_direction_orthogonal p)
    exact ((Submodule.mem_orthogonal' S.direction _).1 horth _
      (AffineSubspace.vsub_mem_direction hz hmem)).le

/-- Coercion of `metricProjAffineMap S hSne hScl` to a function is `metricProj (S : Set H)`. -/
@[simp] theorem coe_metricProjAffineMap (S : AffineSubspace ℝ H) (hSne : (S : Set H).Nonempty)
    (hScl : IsClosed (S : Set H)) :
    ⇑(metricProjAffineMap S hSne hScl) = metricProj (S : Set H) := rfl
/-- The metric projection onto a nonempty closed affine subspace commutes with `AffineMap.lineMap`.
-/
theorem metricProj_lineMap_of_affineSubspace {S : AffineSubspace ℝ H}
    (hSne : (S : Set H).Nonempty) (hScl : IsClosed (S : Set H)) (x y : H) (t : ℝ) :
    metricProj (S : Set H) (AffineMap.lineMap x y t) =
      AffineMap.lineMap (metricProj (S : Set H) x) (metricProj (S : Set H) y) t :=
  (metricProjAffineMap S hSne hScl).apply_lineMap x y t

/-- Subset stability of metric projections: for nonempty closed convex `C ⊆ D`, if
`p = metricProj D b` lies in `C`, then `p = metricProj C b`. -/
theorem eq_metricProj_of_subset {C D : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (hDne : D.Nonempty) (hDcl : IsClosed D) (hDconv : Convex ℝ D)
    (hCD : C ⊆ D) {b p : H} (hpD : p = metricProj D b) (hpC : p ∈ C) :
    p = metricProj C b :=
  (eq_metricProj_iff_inner_le_zero hCne hCcl hCconv).2
    ⟨hpC, fun c hc ↦ ((eq_metricProj_iff_inner_le_zero hDne hDcl hDconv).1 hpD).2 c (hCD hc)⟩

/-- Iterated alternating projection operator $\Pi_n^{A,B}(x) = (P_A \circ P_B)^n(x)$. -/
noncomputable def altProjIter (A B : Set H) (n : ℕ) (x : H) : H :=
  ((metricProj A) ∘ (metricProj B))^[n] x
/-- Definitional unfolding of `altProjIter`. -/
theorem altProjIter_def (A B : Set H) (n : ℕ) (x : H) :
    altProjIter A B n x = ((metricProj A) ∘ (metricProj B))^[n] x := rfl
/-- Zero steps of `altProjIter` return `x`. -/
@[simp] theorem altProjIter_zero (A B : Set H) (x : H) : altProjIter A B 0 x = x := rfl
/-- One outer step of `altProjIter` applies `metricProj B` followed by `metricProj A`. -/
@[simp] theorem altProjIter_succ' (A B : Set H) (n : ℕ) (x : H) :
    altProjIter A B (n + 1) x = metricProj A (metricProj B (altProjIter A B n x)) :=
  Function.iterate_succ_apply' ((metricProj A) ∘ (metricProj B)) n x
/-- Semigroup law for `altProjIter`. -/
theorem altProjIter_add (A B : Set H) (m n : ℕ) (x : H) :
    altProjIter A B (m + n) x = altProjIter A B m (altProjIter A B n x) :=
  Function.iterate_add_apply ((metricProj A) ∘ (metricProj B)) m n x
/-- `1`-Lipschitz bound for `altProjIter A B n` when `A, B` are nonempty, closed, and convex. -/
theorem norm_altProjIter_sub_le {A B : Set H} (hAne : A.Nonempty) (hAcl : IsClosed A)
    (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (n : ℕ) (x y : H) : ‖altProjIter A B n x - altProjIter A B n y‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ _ ih =>
    simp only [altProjIter_succ']
    exact (norm_metricProj_sub_le hAne hAcl hAconv _ _).trans
      ((norm_metricProj_sub_le hBne hBcl hBconv _ _).trans ih)
/-- Equivariance of `altProjIter` under simultaneous translation `A + {c}`, `B + {c}`. -/
theorem altProjIter_add_singleton (A B : Set H) (c : H) (n : ℕ) (x : H) :
    altProjIter (A + {c}) (B + {c}) n (x + c) = altProjIter A B n x + c := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [altProjIter_succ', ih, metricProj_add_singleton]

/-- Unperturbed alternating projection sequence $a_n = \Pi_n^{A,B}(a_0)$. -/
noncomputable def altProjSeqA (A B : Set H) (a₀ : H) (n : ℕ) : H := altProjIter A B n a₀
/-- Definitional unfolding of `altProjSeqA`. -/
theorem altProjSeqA_def (A B : Set H) (a₀ : H) (n : ℕ) :
    altProjSeqA A B a₀ n = altProjIter A B n a₀ := rfl
/-- Initial term of `altProjSeqA`. -/
@[simp] theorem altProjSeqA_zero (A B : Set H) (a₀ : H) : altProjSeqA A B a₀ 0 = a₀ := rfl
/-- Recurrence step for `altProjSeqA`. -/
@[simp] theorem altProjSeqA_succ (A B : Set H) (a₀ : H) (n : ℕ) :
    altProjSeqA A B a₀ (n + 1) = metricProj A (metricProj B (altProjSeqA A B a₀ n)) :=
  altProjIter_succ' A B n a₀
/-- Unperturbed alternating projection sequence $b_{n+1} = P_B(\Pi_n^{A,B}(a_0))$ indexed at `n`. -/
noncomputable def altProjSeqB (A B : Set H) (a₀ : H) (n : ℕ) : H :=
  metricProj B (altProjIter A B n a₀)
/-- Definitional unfolding of `altProjSeqB`. -/
theorem altProjSeqB_def (A B : Set H) (a₀ : H) (n : ℕ) :
    altProjSeqB A B a₀ n = metricProj B (altProjIter A B n a₀) := rfl

/-- Perturbed alternating projection sequence `a_n` along `A_seq` and `B_seq`: step `n` projects
onto `B_seq n` then onto `A_seq n`. -/
noncomputable def pertAltProjSeqA (A_seq B_seq : ℕ → Set H) (a₀ : H) : ℕ → H
  | 0 => a₀
  | n + 1 => metricProj (A_seq n) (metricProj (B_seq n) (pertAltProjSeqA A_seq B_seq a₀ n))
/-- Initial term of `pertAltProjSeqA`. -/
@[simp] theorem pertAltProjSeqA_zero (A_seq B_seq : ℕ → Set H) (a₀ : H) :
    pertAltProjSeqA A_seq B_seq a₀ 0 = a₀ := rfl
/-- Recurrence step of `pertAltProjSeqA`. -/
@[simp] theorem pertAltProjSeqA_succ (A_seq B_seq : ℕ → Set H) (a₀ : H) (n : ℕ) :
    pertAltProjSeqA A_seq B_seq a₀ (n + 1) =
      metricProj (A_seq n) (metricProj (B_seq n) (pertAltProjSeqA A_seq B_seq a₀ n)) := rfl
/-- Perturbed alternating projection sequence `b_{n+1} = P_{B_n}(a_n)` indexed at `n : ℕ`. -/
noncomputable def pertAltProjSeqB (A_seq B_seq : ℕ → Set H) (a₀ : H) (n : ℕ) : H :=
  metricProj (B_seq n) (pertAltProjSeqA A_seq B_seq a₀ n)
/-- Definitional unfolding of `pertAltProjSeqB`. -/
theorem pertAltProjSeqB_def (A_seq B_seq : ℕ → Set H) (a₀ : H) (n : ℕ) :
    pertAltProjSeqB A_seq B_seq a₀ n =
      metricProj (B_seq n) (pertAltProjSeqA A_seq B_seq a₀ n) := rfl
/-- Unfolding lemma for `pertAltProjSeqB` at index `n`. -/
@[simp] theorem pertAltProjSeqB_apply (A_seq B_seq : ℕ → Set H) (a₀ : H) (n : ℕ) :
    pertAltProjSeqB A_seq B_seq a₀ n =
      metricProj (B_seq n) (pertAltProjSeqA A_seq B_seq a₀ n) := rfl
/-- Constant-sequence agreement of `pertAltProjSeqA` with `altProjSeqA`. -/
@[simp] theorem pertAltProjSeqA_const (A B : Set H) (a₀ : H) (n : ℕ) :
    pertAltProjSeqA (fun _ ↦ A) (fun _ ↦ B) a₀ n = altProjSeqA A B a₀ n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [ih]
/-- Constant-sequence agreement of `pertAltProjSeqB` with `altProjSeqB`. -/
theorem pertAltProjSeqB_const (A B : Set H) (a₀ : H) (n : ℕ) :
    pertAltProjSeqB (fun _ ↦ A) (fun _ ↦ B) a₀ n = altProjSeqB A B a₀ n := by
  simp [altProjSeqB, altProjSeqA]
/-- Equivariance of `pertAltProjSeqA` under simultaneous translation by `c`. -/
theorem pertAltProjSeqA_add_singleton (A_seq B_seq : ℕ → Set H) (c a₀ : H) (n : ℕ) :
    pertAltProjSeqA (fun k ↦ A_seq k + {c}) (fun k ↦ B_seq k + {c}) (a₀ + c) n =
      pertAltProjSeqA A_seq B_seq a₀ n + c := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [pertAltProjSeqA_succ, ih, metricProj_add_singleton]
/-- Equivariance of `pertAltProjSeqB` under simultaneous translation by `c`. -/
theorem pertAltProjSeqB_add_singleton (A_seq B_seq : ℕ → Set H) (c a₀ : H) (n : ℕ) :
    pertAltProjSeqB (fun k ↦ A_seq k + {c}) (fun k ↦ B_seq k + {c}) (a₀ + c) n =
      pertAltProjSeqB A_seq B_seq a₀ n + c := by
  simp only [pertAltProjSeqB_apply, pertAltProjSeqA_add_singleton, metricProj_add_singleton]

/-- Displacement vector $v = P_{\overline{B - A}}(0)$ for the pair `(A, B)`. -/
noncomputable def displacementVec (A B : Set H) : H := metricProj (closure (B - A)) 0
/-- Definitional unfolding of `displacementVec`. -/
theorem displacementVec_def (A B : Set H) :
    displacementVec A B = metricProj (closure (B - A)) 0 := rfl
/-- When `A ∩ B` is nonempty and `A, B` are convex, `displacementVec A B = 0`. -/
theorem displacementVec_eq_zero_of_inter_nonempty {A B : Set H} (hAB : (A ∩ B).Nonempty)
    (hAconv : Convex ℝ A) (hBconv : Convex ℝ B) : displacementVec A B = 0 := by
  obtain ⟨x, hxA, hxB⟩ := hAB
  have h0 : (0 : H) ∈ closure (B - A) := subset_closure ⟨x, hxB, x, hxA, sub_self x⟩
  exact metricProj_eq_self_of_mem ⟨0, h0⟩ isClosed_closure (hBconv.sub hAconv).closure h0
/-- Invariance of `displacementVec` under simultaneous translation by `c`. -/
theorem displacementVec_add_singleton (A B : Set H) (c : H) :
    displacementVec (A + {c}) (B + {c}) = displacementVec A B := by
  have hsub : (B + {c}) - (A + {c}) = B - A := by
    ext x; constructor
    · rintro ⟨_, ⟨b, hb, _, h1, rfl⟩, _, ⟨a, ha, _, h2, rfl⟩, rfl⟩
      rw [Set.mem_singleton_iff] at h1 h2; cases h1; cases h2
      dsimp only; exact ⟨b, hb, a, ha, (add_sub_add_right_eq_sub b a c).symm⟩
    · rintro ⟨b, hb, a, ha, rfl⟩
      exact ⟨b + c, ⟨b, hb, c, rfl, rfl⟩, a + c, ⟨a, ha, c, rfl, rfl⟩,
        add_sub_add_right_eq_sub b a c⟩
  rw [displacementVec, displacementVec, hsub]
/-- For nonempty convex `A, B`, `‖displacementVec A B‖ = setDist A B`. -/
theorem norm_displacementVec_eq_setDist {A B : Set H} (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    (hBne : B.Nonempty) (hBconv : Convex ℝ B) :
    ‖displacementVec A B‖ = setDist A B := by
  rw [displacementVec, ← dist_zero_left,
    dist_metricProj_eq_infDist (hBne.sub hAne).closure isClosed_closure (hBconv.sub hAconv).closure,
    Metric.infDist_closure, setDist_eq_infDist_zero_sub hAne hBne]

private theorem sub_eq_displacementVec_of_norm_eq {A B : Set H} (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBconv : Convex ℝ B) {a b : H}
    (ha : a ∈ A) (hb : b ∈ B) (hba : ‖b - a‖ = ‖displacementVec A B‖) :
    b - a = displacementVec A B := by
  set v := displacementVec A B
  have hv := ((eq_metricProj_iff_inner_le_zero (hBne.sub hAne).closure isClosed_closure
    (hBconv.sub hAconv).closure).1 (displacementVec_def A B)).2
    (b - a) (subset_closure (Set.sub_mem_sub hb ha))
  rw [zero_sub, inner_neg_left, neg_nonpos, inner_sub_right, real_inner_self_eq_norm_sq,
    sub_nonneg, real_inner_comm] at hv
  have hpyth : ‖(b - a) - v‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖b - a‖ ^ 2 := by linarith [norm_sub_sq_real (b - a) v]
  rw [hba] at hpyth
  exact sub_eq_zero.1 (norm_eq_zero.1
    (le_antisymm (by nlinarith [norm_nonneg ((b - a) - v)]) (norm_nonneg _)))

/-- For `a ∈ bestApproxLeft A B`, `metricProj B a = a + displacementVec A B`. -/
theorem metricProj_right_of_mem_bestApproxLeft {A B : Set H} (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    {a : H} (ha : a ∈ bestApproxLeft A B) :
    metricProj B a = a + displacementVec A B := by
  have heq := sub_eq_displacementVec_of_norm_eq hAne hAconv hBne hBconv ha.1
    (metricProj_mem hBne hBcl hBconv a) (by
      rw [norm_sub_rev, norm_sub_metricProj_eq_infDist hBne hBcl hBconv a, ha.2,
        norm_displacementVec_eq_setDist hAne hAconv hBne hBconv])
  rw [← heq]; abel

/-- For `b ∈ bestApproxRight A B`, `metricProj A b = b - displacementVec A B`. -/
theorem metricProj_left_of_mem_bestApproxRight {A B : Set H} (hAne : A.Nonempty)
    (hAcl : IsClosed A) (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBconv : Convex ℝ B)
    {b : H} (hb : b ∈ bestApproxRight A B) :
    metricProj A b = b - displacementVec A B := by
  have heq := sub_eq_displacementVec_of_norm_eq hAne hAconv hBne hBconv
    (metricProj_mem hAne hAcl hAconv b) hb.1 (by
      rw [norm_sub_metricProj_eq_infDist hAne hAcl hAconv b, hb.2,
        norm_displacementVec_eq_setDist hAne hAconv hBne hBconv])
  rw [← heq]; abel

/-- Identity $E = A \cap (B - v)$ for nonempty closed convex `B` and nonempty convex `A`. -/
theorem bestApproxLeft_eq_inter_sub_displacementVec {A B : Set H} (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B) :
    bestApproxLeft A B = A ∩ (B - {displacementVec A B}) := by
  ext a; constructor
  · intro ha
    have hb : a + displacementVec A B ∈ B := by
      rw [← metricProj_right_of_mem_bestApproxLeft hAne hAconv hBne hBcl hBconv ha]
      exact metricProj_mem hBne hBcl hBconv a
    exact ⟨ha.1, a + displacementVec A B, hb, displacementVec A B, rfl, add_sub_cancel_right _ _⟩
  · rintro ⟨haA, b, hbB, _, rfl, rfl⟩
    refine ⟨haA, le_antisymm ((Metric.infDist_le_dist_of_mem hbB).trans ?_)
      (setDist_le_infDist haA hBne)⟩
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg,
      norm_displacementVec_eq_setDist hAne hAconv hBne hBconv]

/-- Identity $F = B \cap (A + v)$ for nonempty closed convex `A` and nonempty convex `B`. -/
theorem bestApproxRight_eq_inter_add_displacementVec {A B : Set H} (hAne : A.Nonempty)
    (hAcl : IsClosed A) (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBconv : Convex ℝ B) :
    bestApproxRight A B = B ∩ (A + {displacementVec A B}) := by
  ext b; constructor
  · intro hb
    have ha : b - displacementVec A B ∈ A := by
      rw [← metricProj_left_of_mem_bestApproxRight hAne hAcl hAconv hBne hBconv hb]
      exact metricProj_mem hAne hAcl hAconv b
    exact ⟨hb.1, b - displacementVec A B, ha, displacementVec A B, rfl, sub_add_cancel _ _⟩
  · rintro ⟨hbB, a, haA, _, rfl, rfl⟩
    refine ⟨hbB, le_antisymm ((Metric.infDist_le_dist_of_mem haA).trans ?_)
      (setDist_comm A B ▸ setDist_le_infDist hbB hAne)⟩
    rw [dist_eq_norm, add_sub_cancel_left,
      norm_displacementVec_eq_setDist hAne hAconv hBne hBconv]

/-- Translation identity $E + v = F$ between best approximation sets. -/
theorem bestApproxLeft_add_displacementVec_eq_bestApproxRight {A B : Set H} (hAne : A.Nonempty)
    (hAcl : IsClosed A) (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B)
    (hBconv : Convex ℝ B) :
    bestApproxLeft A B + {displacementVec A B} = bestApproxRight A B := by
  rw [bestApproxLeft_eq_inter_sub_displacementVec hAne hAconv hBne hBcl hBconv,
    bestApproxRight_eq_inter_add_displacementVec hAne hAcl hAconv hBne hBconv]
  ext y; constructor
  · rintro ⟨a, ⟨haA, b, hbB, _, rfl, rfl⟩, _, rfl, rfl⟩
    dsimp only; rw [sub_add_cancel]
    exact ⟨hbB, b - displacementVec A B, haA, displacementVec A B, rfl, sub_add_cancel _ _⟩
  · rintro ⟨hyB, a, haA, _, rfl, rfl⟩
    exact ⟨a, ⟨haA, a + displacementVec A B, hyB, displacementVec A B, rfl,
      add_sub_cancel_right _ _⟩, displacementVec A B, rfl, rfl⟩

/-- Closedness of `bestApproxLeft A B` for nonempty closed convex `A, B`. -/
theorem isClosed_bestApproxLeft {A B : Set H} (hAne : A.Nonempty) (hAcl : IsClosed A)
    (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B) :
    IsClosed (bestApproxLeft A B) := by
  rw [bestApproxLeft_eq_inter_sub_displacementVec hAne hAconv hBne hBcl hBconv,
    sub_singleton_eq_add_neg_singleton]
  exact hAcl.inter (hBcl.add_right_of_isCompact isCompact_singleton)
/-- Convexity of `bestApproxLeft A B` for nonempty closed convex `A, B`. -/
theorem convex_bestApproxLeft {A B : Set H} (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B) :
    Convex ℝ (bestApproxLeft A B) := by
  rw [bestApproxLeft_eq_inter_sub_displacementVec hAne hAconv hBne hBcl hBconv]
  exact hAconv.inter (hBconv.sub (convex_singleton _))
/-- Closedness of `bestApproxRight A B` for nonempty closed convex `A, B`. -/
theorem isClosed_bestApproxRight {A B : Set H} (hAne : A.Nonempty) (hAcl : IsClosed A)
    (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B) :
    IsClosed (bestApproxRight A B) :=
  bestApproxRight_eq_bestApproxLeft_swap A B ▸
    isClosed_bestApproxLeft hBne hBcl hBconv hAne hAcl hAconv
/-- Convexity of `bestApproxRight A B` for nonempty closed convex `A, B`. -/
theorem convex_bestApproxRight {A B : Set H} (hAne : A.Nonempty) (hAcl : IsClosed A)
    (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBconv : Convex ℝ B) :
    Convex ℝ (bestApproxRight A B) :=
  bestApproxRight_eq_bestApproxLeft_swap A B ▸
    convex_bestApproxLeft hBne hBconv hAne hAcl hAconv

/-- For `a ∈ bestApproxLeft A B`, `metricProj (bestApproxRight A B) a = a + displacementVec A B`.
-/
theorem metricProj_bestApproxRight_of_mem_bestApproxLeft {A B : Set H} (hAne : A.Nonempty)
    (hAcl : IsClosed A) (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B)
    (hBconv : Convex ℝ B) {a : H} (ha : a ∈ bestApproxLeft A B) :
    metricProj (bestApproxRight A B) a = a + displacementVec A B := by
  have hpF : a + displacementVec A B ∈ bestApproxRight A B := by
    rw [← bestApproxLeft_add_displacementVec_eq_bestApproxRight hAne hAcl hAconv hBne hBcl hBconv]
    exact Set.add_mem_add ha (Set.mem_singleton _)
  exact (eq_metricProj_of_subset ⟨_, hpF⟩
    (isClosed_bestApproxRight hAne hAcl hAconv hBne hBcl hBconv)
    (convex_bestApproxRight hAne hAcl hAconv hBne hBconv) hBne hBcl hBconv (fun _ h ↦ h.1)
    (metricProj_right_of_mem_bestApproxLeft hAne hAconv hBne hBcl hBconv ha).symm hpF).symm

/-- For `b ∈ bestApproxRight A B`, `metricProj (bestApproxLeft A B) b = b - displacementVec A B`.
-/
theorem metricProj_bestApproxLeft_of_mem_bestApproxRight {A B : Set H} (hAne : A.Nonempty)
    (hAcl : IsClosed A) (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B)
    (hBconv : Convex ℝ B) {b : H} (hb : b ∈ bestApproxRight A B) :
    metricProj (bestApproxLeft A B) b = b - displacementVec A B := by
  have hpE : b - displacementVec A B ∈ bestApproxLeft A B := by
    rw [bestApproxLeft_eq_inter_sub_displacementVec hAne hAconv hBne hBcl hBconv]
    rw [bestApproxRight_eq_inter_add_displacementVec hAne hAcl hAconv hBne hBconv] at hb
    obtain ⟨hbB, a, haA, _, rfl, rfl⟩ := hb; dsimp only; rw [add_sub_cancel_right]
    exact ⟨haA, a + displacementVec A B, hbB, displacementVec A B, rfl, add_sub_cancel_right _ _⟩
  exact (eq_metricProj_of_subset ⟨_, hpE⟩
    (isClosed_bestApproxLeft hAne hAcl hAconv hBne hBcl hBconv)
    (convex_bestApproxLeft hAne hAconv hBne hBcl hBconv) hAne hAcl hAconv (fun _ h ↦ h.1)
    (metricProj_left_of_mem_bestApproxRight hAne hAcl hAconv hBne hBconv hb).symm hpE).symm

/-- Fixed-point identity `bestApproxLeft A B = Function.fixedPoints (metricProj A ∘ metricProj B)`
for nonempty closed convex `A, B`. -/
theorem bestApproxLeft_eq_fixedPoints {A B : Set H} (hAne : A.Nonempty) (hAcl : IsClosed A)
    (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B) :
    bestApproxLeft A B = Function.fixedPoints (metricProj A ∘ metricProj B) := by
  ext a; simp only [Function.mem_fixedPoints_iff, Function.comp_apply]; constructor
  · intro ha
    have hbF : a + displacementVec A B ∈ bestApproxRight A B := by
      rw [← bestApproxLeft_add_displacementVec_eq_bestApproxRight
        hAne hAcl hAconv hBne hBcl hBconv]
      exact Set.add_mem_add ha (Set.mem_singleton _)
    rw [metricProj_right_of_mem_bestApproxLeft hAne hAconv hBne hBcl hBconv ha,
      metricProj_left_of_mem_bestApproxRight hAne hAcl hAconv hBne hBconv hbF,
      add_sub_cancel_right]
  · intro hfix
    set b := metricProj B a
    have hbB : b ∈ B := metricProj_mem hBne hBcl hBconv a
    have haA : a ∈ A := hfix ▸ metricProj_mem hAne hAcl hAconv b
    have hA_var := ((eq_metricProj_iff_inner_le_zero hAne hAcl hAconv).1 hfix.symm).2
    have hB_var := ((eq_metricProj_iff_inner_le_zero hBne hBcl hBconv).1 (rfl : b = _)).2
    refine ⟨haA, le_antisymm ((Metric.infDist_le_dist_of_mem hbB).trans ?_)
      (setDist_le_infDist haA hBne)⟩
    rw [dist_eq_norm, norm_sub_rev, le_setDist_iff hAne hBne]; intro a' ha' b' hb'
    have hid : ⟪b - a, b' - a'⟫ - ‖b - a‖ ^ 2 = -⟪b - a, a' - a⟫ - ⟪a - b, b' - b⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      have hba : a - b = -(b - a) := by abel
      have hsplit : b' - a' - (b - a) = -(a' - a) + (b' - b) := by abel
      rw [← inner_sub_right, hsplit, inner_add_right, inner_neg_right, hba, inner_neg_left]; ring
    have hsum : ‖b - a‖ ^ 2 ≤ ⟪b - a, b' - a'⟫ := by linarith [hA_var a' ha', hB_var b' hb']
    rw [norm_sub_rev a' b']
    rcases eq_or_lt_of_le (norm_nonneg (b - a)) with h0 | hpos
    · rw [← h0]; exact norm_nonneg _
    · nlinarith [real_inner_le_norm (b - a) (b' - a')]

/-- Fixed-point identity `bestApproxRight A B = Function.fixedPoints (metricProj B ∘ metricProj A)`
for nonempty closed convex `A, B`. -/
theorem bestApproxRight_eq_fixedPoints {A B : Set H} (hAne : A.Nonempty) (hAcl : IsClosed A)
    (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B) :
    bestApproxRight A B = Function.fixedPoints (metricProj B ∘ metricProj A) := by
  rw [bestApproxRight_eq_bestApproxLeft_swap,
    bestApproxLeft_eq_fixedPoints hBne hBcl hBconv hAne hAcl hAconv]

end MetricProjAndAltProj

/-! ### 4. Weak-Compactness Sum and Difference Closedness in Hilbert Space -/

section WeakCompactSum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  refine ⟨e.symm (Φ.comp e.toContinuousLinearMap), ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf : f = e (e.symm f) := (e.apply_symm_apply f).symm
  change f (e.symm (Φ.comp e.toContinuousLinearMap)) = Φ f; conv_lhs => rw [hf]
  change ⟪e.symm f, e.symm (Φ.comp e.toContinuousLinearMap)⟫ = Φ f; rw [real_inner_comm]
  change (e (e.symm (Φ.comp e.toContinuousLinearMap))) (e.symm f) = Φ f
  rw [e.apply_symm_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    e.apply_symm_apply]

/-- In a real Hilbert space, if `C, K` are closed and convex and `K` is bounded, then `C + K` is
norm-closed. -/
theorem isClosed_add_of_isClosed_convex_isBounded {C K : Set H} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    (hKbd : Bornology.IsBounded K) : IsClosed (C + K) := by
  have hK_wk : IsCompact (toWeakSpace ℝ H '' K) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      surjective_inclusionInDoubleDual_hilbert hKcl hKconv hKbd
  have hC_wk : IsClosed (toWeakSpace ℝ H '' C) := by
    rw [← closure_eq_iff_isClosed, ← hCconv.toWeakSpace_closure ℝ, hCcl.closure_eq]
  have himg : toWeakSpace ℝ H '' (C + K) = (toWeakSpace ℝ H '' C) + (toWeakSpace ℝ H '' K) := by
    ext y; constructor
    · rintro ⟨_, ⟨c, hc, k, hk, rfl⟩, rfl⟩
      exact ⟨toWeakSpace ℝ H c, ⟨c, hc, rfl⟩, toWeakSpace ℝ H k, ⟨k, hk, rfl⟩,
        (map_add (toWeakSpace ℝ H) c k).symm⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨c + k, Set.add_mem_add hc hk, map_add (toWeakSpace ℝ H) c k⟩
  have hCK_wk : IsClosed (toWeakSpace ℝ H '' (C + K)) :=
    himg ▸ hC_wk.add_right_of_isCompact hK_wk
  have hpre : (toWeakSpaceCLM ℝ H) ⁻¹' (toWeakSpace ℝ H '' (C + K)) = C + K := by
    ext x; simp [(toWeakSpace ℝ H).injective.eq_iff]
  exact hpre ▸ hCK_wk.preimage (toWeakSpaceCLM ℝ H).continuous
/-- Symmetric form: if `K, C` are closed and convex and `K` is bounded, then `K + C` is closed. -/
theorem isClosed_add_of_isClosed_convex_isBounded_left {K C : Set H} (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (hKbd : Bornology.IsBounded K) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) : IsClosed (K + C) :=
  add_comm K C ▸ isClosed_add_of_isClosed_convex_isBounded hCcl hCconv hKcl hKconv hKbd
/-- In a real Hilbert space, if `K, C` are closed and convex and `K` is bounded, then `K - C` is
norm-closed. -/
theorem isClosed_sub_of_isClosed_convex_isBounded {K C : Set H} (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (hKbd : Bornology.IsBounded K) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) : IsClosed (K - C) := by
  rw [sub_eq_add_neg, add_comm]
  exact isClosed_add_of_isClosed_convex_isBounded hCcl.neg hCconv.neg hKcl hKconv hKbd

end WeakCompactSum

/-! ### 5. Regularity, Bounded Regularity, d-Stability, and Translation Invariance -/

section RegularityAndDStability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Regularity of a pair `(A, B)` of nonempty closed convex sets with nonempty `E, F`. -/
def IsRegularPair (A B : Set H) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧
  (bestApproxLeft A B).Nonempty ∧ (bestApproxRight A B).Nonempty ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : H,
    max (infDist x A) (infDist x (B - {displacementVec A B})) ≤ δ →
      infDist x (bestApproxLeft A B) ≤ ε
/-- Definitional unfolding of `IsRegularPair`. -/
theorem isRegularPair_def (A B : Set H) :
    IsRegularPair A B =
      (A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧
        (bestApproxLeft A B).Nonempty ∧ (bestApproxRight A B).Nonempty ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : H,
          max (infDist x A) (infDist x (B - {displacementVec A B})) ≤ δ →
            infDist x (bestApproxLeft A B) ≤ ε) := rfl
/-- Equivalence characterization of `IsRegularPair`. -/
@[simp, grind =] theorem isRegularPair_iff {A B : Set H} :
    IsRegularPair A B ↔
      A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧
        (bestApproxLeft A B).Nonempty ∧ (bestApproxRight A B).Nonempty ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : H,
          max (infDist x A) (infDist x (B - {displacementVec A B})) ≤ δ →
            infDist x (bestApproxLeft A B) ≤ ε := Iff.rfl
/-- Bounded regularity of a pair `(A, B)`: the modulus holds on every `closedBall 0 r` (`r > 0`). -/
def IsBoundedlyRegularPair (A B : Set H) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧
  (bestApproxLeft A B).Nonempty ∧ (bestApproxRight A B).Nonempty ∧
  ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closedBall (0 : H) r,
    max (infDist x A) (infDist x (B - {displacementVec A B})) ≤ δ →
      infDist x (bestApproxLeft A B) ≤ ε
/-- Definitional unfolding of `IsBoundedlyRegularPair`. -/
theorem isBoundedlyRegularPair_def (A B : Set H) :
    IsBoundedlyRegularPair A B =
      (A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧
        (bestApproxLeft A B).Nonempty ∧ (bestApproxRight A B).Nonempty ∧
        ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closedBall (0 : H) r,
          max (infDist x A) (infDist x (B - {displacementVec A B})) ≤ δ →
            infDist x (bestApproxLeft A B) ≤ ε) := rfl
/-- Equivalence characterization of `IsBoundedlyRegularPair`. -/
@[simp, grind =] theorem isBoundedlyRegularPair_iff {A B : Set H} :
    IsBoundedlyRegularPair A B ↔
      A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧
        (bestApproxLeft A B).Nonempty ∧ (bestApproxRight A B).Nonempty ∧
        ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closedBall (0 : H) r,
          max (infDist x A) (infDist x (B - {displacementVec A B})) ≤ δ →
            infDist x (bestApproxLeft A B) ≤ ε := Iff.rfl
/-- Every regular pair is boundedly regular. -/
theorem IsRegularPair.isBoundedlyRegularPair {A B : Set H} (h : IsRegularPair A B) :
    IsBoundedlyRegularPair A B :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, hreg⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun _ _ ε hε ↦
    let ⟨δ, hδ, hmod⟩ := hreg ε hε; ⟨δ, hδ, fun x _ hx ↦ hmod x hx⟩⟩

/-- When `bestApproxLeft A B` is bounded, regularity and bounded regularity are equivalent. -/
theorem isRegularPair_iff_isBoundedlyRegularPair_of_isBounded {A B : Set H}
    (hEbd : IsBounded (bestApproxLeft A B)) :
    IsRegularPair A B ↔ IsBoundedlyRegularPair A B := by
  refine ⟨IsRegularPair.isBoundedlyRegularPair, fun h ↦ ?_⟩
  obtain ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hE, hF, hbreg⟩ := h
  refine ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hE, hF, fun ε hε ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := hE; have hEne : (bestApproxLeft A B).Nonempty := ⟨e₀, he₀⟩
  obtain ⟨R₁, hR₁⟩ := hEbd.subset_closedBall (0 : H)
  let R₀ : ℝ := max R₁ 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
  have hE_norm : ∀ e ∈ bestApproxLeft A B, ‖e‖ ≤ R₀ := fun e he ↦ by
    have hm := hR₁ he; rw [mem_closedBall, dist_zero_right] at hm; exact hm.trans (le_max_left R₁ 1)
  have he₀_inter : e₀ ∈ A ∩ (B - {displacementVec A B}) := by
    rwa [← bestApproxLeft_eq_inter_sub_displacementVec hAne hAconv hBne hBcl hBconv]
  obtain ⟨δ, hδ, hmod⟩ := hbreg (3 * R₀ + 1) (by positivity) (min ε (1 / 2))
    (lt_min hε (by norm_num))
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  rcases le_or_gt ‖x - e₀‖ (2 * R₀ + 1) with hclose | hfar
  · have hxr : x ∈ closedBall (0 : H) (3 * R₀ + 1) := by
      rw [mem_closedBall, dist_zero_right]; linarith [norm_le_insert' x e₀, hE_norm e₀ he₀]
    exact (hmod x hxr hx).trans (min_le_left _ _)
  · exfalso; have hxd_pos : 0 < ‖x - e₀‖ := by linarith
    let t : ℝ := (2 * R₀ + 1) / ‖x - e₀‖
    have ht0 : 0 ≤ t := div_nonneg (by positivity) hxd_pos.le
    have ht1 : t ≤ 1 := (div_le_one hxd_pos).2 hfar.le
    let y : H := (1 - t) • e₀ + t • x
    have hye₀ : y - e₀ = t • (x - e₀) := by dsimp [y]; rw [sub_smul, one_smul, smul_sub]; abel
    have hynorm_diff : ‖y - e₀‖ = 2 * R₀ + 1 := by
      rw [hye₀, norm_smul, Real.norm_of_nonneg ht0, div_mul_cancel₀ _ hxd_pos.ne']
    have hyr : y ∈ closedBall (0 : H) (3 * R₀ + 1) := by
      rw [mem_closedBall, dist_zero_right]; linarith [norm_le_insert' y e₀, hE_norm e₀ he₀]
    have hyA := infDist_line_combo_le hAne hAconv he₀_inter.1 ht0 ht1 (x := x)
    have hyB := infDist_line_combo_le (hBne.sub (singleton_nonempty _))
      (hBconv.sub (convex_singleton _)) he₀_inter.2 ht0 ht1 (x := x)
    have hy_le : infDist y (bestApproxLeft A B) ≤ 1 / 2 :=
      (hmod y hyr ((max_le_max hyA hyB).trans hx)).trans (min_le_right _ _)
    have hy_ge : 1 ≤ infDist y (bestApproxLeft A B) := by
      rw [le_infDist hEne]; intro e he; rw [dist_eq_norm]
      have htri : ‖y - e₀‖ ≤ ‖y - e‖ + (‖e‖ + ‖e₀‖) :=
        (norm_sub_le_norm_sub_add_norm_sub y e e₀).trans (add_le_add_right (norm_sub_le e e₀) _)
      linarith [hE_norm e he, hE_norm e₀ he₀]
    linarith

/-- $d$-stability of a pair `(A, B)` of nonempty closed convex sets. -/
def IsDStablePair (A B : Set H) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧
  ∀ A_seq B_seq : ℕ → Set H,
    (∀ n, (A_seq n).Nonempty ∧ IsClosed (A_seq n) ∧ Convex ℝ (A_seq n)) →
    (∀ n, (B_seq n).Nonempty ∧ IsClosed (B_seq n) ∧ Convex ℝ (B_seq n)) →
    AttouchWetsTendsto A_seq A → AttouchWetsTendsto B_seq B → ∀ a₀ : H,
      Tendsto (fun n ↦ infEDist (pertAltProjSeqA A_seq B_seq a₀ (n + 1)) (bestApproxLeft A B))
        atTop (nhds 0) ∧
      Tendsto (fun n ↦ infEDist (pertAltProjSeqB A_seq B_seq a₀ n) (bestApproxRight A B))
        atTop (nhds 0)
/-- Definitional unfolding of `IsDStablePair`. -/
theorem isDStablePair_def (A B : Set H) :
    IsDStablePair A B =
      (A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧
        ∀ A_seq B_seq : ℕ → Set H,
          (∀ n, (A_seq n).Nonempty ∧ IsClosed (A_seq n) ∧ Convex ℝ (A_seq n)) →
          (∀ n, (B_seq n).Nonempty ∧ IsClosed (B_seq n) ∧ Convex ℝ (B_seq n)) →
          AttouchWetsTendsto A_seq A → AttouchWetsTendsto B_seq B → ∀ a₀ : H,
            Tendsto (fun n ↦ infEDist (pertAltProjSeqA A_seq B_seq a₀ (n + 1)) (bestApproxLeft A B))
              atTop (nhds 0) ∧
            Tendsto (fun n ↦ infEDist (pertAltProjSeqB A_seq B_seq a₀ n) (bestApproxRight A B))
              atTop (nhds 0)) := rfl
/-- Equivalence characterization of `IsDStablePair`. -/
@[simp, grind =] theorem isDStablePair_iff {A B : Set H} :
    IsDStablePair A B ↔
      A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧
        ∀ A_seq B_seq : ℕ → Set H,
          (∀ n, (A_seq n).Nonempty ∧ IsClosed (A_seq n) ∧ Convex ℝ (A_seq n)) →
          (∀ n, (B_seq n).Nonempty ∧ IsClosed (B_seq n) ∧ Convex ℝ (B_seq n)) →
          AttouchWetsTendsto A_seq A → AttouchWetsTendsto B_seq B → ∀ a₀ : H,
            Tendsto (fun n ↦ infEDist (pertAltProjSeqA A_seq B_seq a₀ (n + 1)) (bestApproxLeft A B))
              atTop (nhds 0) ∧
            Tendsto (fun n ↦ infEDist (pertAltProjSeqB A_seq B_seq a₀ n) (bestApproxRight A B))
              atTop (nhds 0) := Iff.rfl

/-- Every $d$-stable pair has nonempty left best approximation set `bestApproxLeft A B`. -/
theorem IsDStablePair.bestApproxLeft_nonempty {A B : Set H} (h : IsDStablePair A B) :
    (bestApproxLeft A B).Nonempty :=
  let ⟨h1, h2, h3, h4, h5, h6, hstab⟩ := h
  nonempty_of_tendsto_infEDist_zero ((hstab (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ ⟨h1, h2, h3⟩)
    (fun _ ↦ ⟨h4, h5, h6⟩) (attouchWetsTendsto_const A) (attouchWetsTendsto_const B) 0).1)
/-- Every $d$-stable pair has nonempty right best approximation set `bestApproxRight A B`. -/
theorem IsDStablePair.bestApproxRight_nonempty {A B : Set H} (h : IsDStablePair A B) :
    (bestApproxRight A B).Nonempty :=
  let ⟨h1, h2, h3, h4, h5, h6, hstab⟩ := h
  nonempty_of_tendsto_infEDist_zero ((hstab (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ ⟨h1, h2, h3⟩)
    (fun _ ↦ ⟨h4, h5, h6⟩) (attouchWetsTendsto_const A) (attouchWetsTendsto_const B) 0).2)

/-- Equivalence of `IsDStablePair A B` with nonemptiness of `E` and `F` plus real `Metric.infDist`
convergence. -/
theorem isDStablePair_iff_infDist {A B : Set H} :
    IsDStablePair A B ↔
      A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧
      (bestApproxLeft A B).Nonempty ∧ (bestApproxRight A B).Nonempty ∧
      ∀ A_seq B_seq : ℕ → Set H,
        (∀ n, (A_seq n).Nonempty ∧ IsClosed (A_seq n) ∧ Convex ℝ (A_seq n)) →
        (∀ n, (B_seq n).Nonempty ∧ IsClosed (B_seq n) ∧ Convex ℝ (B_seq n)) →
        AttouchWetsTendsto A_seq A → AttouchWetsTendsto B_seq B → ∀ a₀ : H,
          Tendsto (fun n ↦ infDist (pertAltProjSeqA A_seq B_seq a₀ (n + 1)) (bestApproxLeft A B))
            atTop (nhds 0) ∧
          Tendsto (fun n ↦ infDist (pertAltProjSeqB A_seq B_seq a₀ n) (bestApproxRight A B))
            atTop (nhds 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hE, hF, hstab⟩ ↦ ?_⟩
  · have hE := h.bestApproxLeft_nonempty; have hF := h.bestApproxRight_nonempty
    obtain ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hstab⟩ := h
    refine ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hE, hF,
      fun A_seq B_seq hAs hBs hAaw hBaw a₀ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hstab A_seq B_seq hAs hBs hAaw hBaw a₀
    exact ⟨(tendsto_infEDist_zero_iff_infDist hE _).1 h1,
      (tendsto_infEDist_zero_iff_infDist hF _).1 h2⟩
  · refine ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, fun A_seq B_seq hAs hBs hAaw hBaw a₀ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hstab A_seq B_seq hAs hBs hAaw hBaw a₀
    exact ⟨(tendsto_infEDist_zero_iff_infDist hE _).2 h1,
      (tendsto_infEDist_zero_iff_infDist hF _).2 h2⟩

private theorem isRegularPair_add_singleton {A B : Set H} (h : IsRegularPair A B) (c : H) :
    IsRegularPair (A + {c}) (B + {c}) := by
  obtain ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hE, hF, hreg⟩ := h
  obtain ⟨hA1, hA2, hA3⟩ := isClosedConvex_add_singleton ⟨hAne, hAcl, hAconv⟩ c
  obtain ⟨hB1, hB2, hB3⟩ := isClosedConvex_add_singleton ⟨hBne, hBcl, hBconv⟩ c
  refine ⟨hA1, hA2, hA3, hB1, hB2, hB3,
    by rw [bestApproxLeft_add_singleton]; exact hE.add (singleton_nonempty c),
    by rw [bestApproxRight_add_singleton]; exact hF.add (singleton_nonempty c), fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hmod⟩ := hreg ε hε; refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  rw [displacementVec_add_singleton, add_singleton_sub_singleton_comm] at hx
  have hxc : x = (x - c) + c := (sub_add_cancel x c).symm
  rw [hxc, infDist_add_singleton, infDist_add_singleton] at hx
  rw [bestApproxLeft_add_singleton, hxc, infDist_add_singleton]; exact hmod (x - c) hx
/-- Translation invariance equivalence for `IsRegularPair`. -/
theorem isRegularPair_add_singleton_iff {A B : Set H} (c : H) :
    IsRegularPair (A + {c}) (B + {c}) ↔ IsRegularPair A B :=
  ⟨fun h ↦ by simpa only [add_singleton_add_neg_singleton] using isRegularPair_add_singleton h (-c),
    fun h ↦ isRegularPair_add_singleton h c⟩

private theorem isBoundedlyRegularPair_add_singleton {A B : Set H}
    (h : IsBoundedlyRegularPair A B) (c : H) : IsBoundedlyRegularPair (A + {c}) (B + {c}) := by
  obtain ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hE, hF, hbreg⟩ := h
  obtain ⟨hA1, hA2, hA3⟩ := isClosedConvex_add_singleton ⟨hAne, hAcl, hAconv⟩ c
  obtain ⟨hB1, hB2, hB3⟩ := isClosedConvex_add_singleton ⟨hBne, hBcl, hBconv⟩ c
  refine ⟨hA1, hA2, hA3, hB1, hB2, hB3,
    by rw [bestApproxLeft_add_singleton]; exact hE.add (singleton_nonempty c),
    by rw [bestApproxRight_add_singleton]; exact hF.add (singleton_nonempty c), fun r hr ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hmod⟩ := hbreg (r + ‖c‖) (by positivity) ε hε; refine ⟨δ, hδ, fun x hxr hx ↦ ?_⟩
  rw [displacementVec_add_singleton, add_singleton_sub_singleton_comm] at hx
  have hxc : x = (x - c) + c := (sub_add_cancel x c).symm
  rw [hxc, infDist_add_singleton, infDist_add_singleton] at hx
  rw [bestApproxLeft_add_singleton, hxc, infDist_add_singleton]
  have hyr : x - c ∈ closedBall (0 : H) (r + ‖c‖) := by
    rw [mem_closedBall, dist_zero_right] at hxr ⊢; linarith [norm_sub_le x c]
  exact hmod (x - c) hyr hx
/-- Translation invariance equivalence for `IsBoundedlyRegularPair`. -/
theorem isBoundedlyRegularPair_add_singleton_iff {A B : Set H} (c : H) :
    IsBoundedlyRegularPair (A + {c}) (B + {c}) ↔ IsBoundedlyRegularPair A B :=
  ⟨fun h ↦ by
      simpa only [add_singleton_add_neg_singleton] using
        isBoundedlyRegularPair_add_singleton h (-c),
    fun h ↦ isBoundedlyRegularPair_add_singleton h c⟩

private theorem isDStablePair_add_singleton {A B : Set H} (h : IsDStablePair A B) (c : H) :
    IsDStablePair (A + {c}) (B + {c}) := by
  obtain ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hstab⟩ := h
  obtain ⟨hA1, hA2, hA3⟩ := isClosedConvex_add_singleton ⟨hAne, hAcl, hAconv⟩ c
  obtain ⟨hB1, hB2, hB3⟩ := isClosedConvex_add_singleton ⟨hBne, hBcl, hBconv⟩ c
  refine ⟨hA1, hA2, hA3, hB1, hB2, hB3, fun A_seq B_seq hAs hBs hAaw hBaw a₀ ↦ ?_⟩
  let A_seq' : ℕ → Set H := fun n ↦ A_seq n + {-c}
  let B_seq' : ℕ → Set H := fun n ↦ B_seq n + {-c}
  obtain ⟨h1, h2⟩ := hstab A_seq' B_seq'
    (fun n ↦ isClosedConvex_add_singleton (hAs n) (-c))
    (fun n ↦ isClosedConvex_add_singleton (hBs n) (-c))
    (by simpa only [A_seq', add_singleton_add_neg_singleton] using
      attouchWetsTendsto_add_singleton hAaw (-c))
    (by simpa only [B_seq', add_singleton_add_neg_singleton] using
      attouchWetsTendsto_add_singleton hBaw (-c))
    (a₀ - c)
  have hA_back : (fun k ↦ A_seq' k + {c}) = A_seq := funext fun k ↦ by
    simpa [A_seq'] using add_singleton_add_neg_singleton (A_seq k) (-c)
  have hB_back : (fun k ↦ B_seq' k + {c}) = B_seq := funext fun k ↦ by
    simpa [B_seq'] using add_singleton_add_neg_singleton (B_seq k) (-c)
  have ha₀ : (a₀ - c) + c = a₀ := sub_add_cancel a₀ c
  have heqA : ∀ n, infEDist (pertAltProjSeqA A_seq B_seq a₀ (n + 1))
      (bestApproxLeft (A + {c}) (B + {c})) =
      infEDist (pertAltProjSeqA A_seq' B_seq' (a₀ - c) (n + 1)) (bestApproxLeft A B) := by
    intro n; conv_lhs => rw [← hA_back, ← hB_back, ← ha₀]
    rw [pertAltProjSeqA_add_singleton, bestApproxLeft_add_singleton, infEDist_add_singleton]
  have heqB : ∀ n, infEDist (pertAltProjSeqB A_seq B_seq a₀ n)
      (bestApproxRight (A + {c}) (B + {c})) =
      infEDist (pertAltProjSeqB A_seq' B_seq' (a₀ - c) n) (bestApproxRight A B) := by
    intro n; conv_lhs => rw [← hA_back, ← hB_back, ← ha₀]
    rw [pertAltProjSeqB_add_singleton, bestApproxRight_add_singleton, infEDist_add_singleton]
  simp_rw [heqA, heqB]; exact ⟨h1, h2⟩
/-- Translation invariance equivalence for `IsDStablePair`. -/
theorem isDStablePair_add_singleton_iff {A B : Set H} (c : H) :
    IsDStablePair (A + {c}) (B + {c}) ↔ IsDStablePair A B :=
  ⟨fun h ↦ by simpa only [add_singleton_add_neg_singleton] using isDStablePair_add_singleton h (-c),
    fun h ↦ isDStablePair_add_singleton h c⟩

end RegularityAndDStability
end Papers.arxiv_2511_07953
