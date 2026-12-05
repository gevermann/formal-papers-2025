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

public import Papers.arxiv_2511_07953.ForwardRegularity
public import Papers.arxiv_2511_07953.SteeringLemmas

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Main Results: Variational Stability Characterizes Regularity

Converse regularity implications and the main equivalence between regularity and variational
$d$-stability of alternating projection sequences in a real Hilbert space, formalized in Lean with
standard axioms:

1. **Lack of regularity in the separated case**: separation of $A$ and $B - v$ by the hyperplane
   orthogonal to the displacement vector $v = P_{\overline{B - A}}(0)$, constancy of
   $\langle v, \cdot \rangle$ on `bestApproxLeft A B`, and extraction of hyperplane-aligned
   lack-of-regularity witnesses (`exists_lack_of_regularity_seq_of_disjoint`).
2. **Block-interleaved Attouch–Wets perturbations**: concatenation of unperturbed blocks on $(A, B)$
   with perturbed steering blocks on $(\widehat{A}_h, \widehat{B}_h)$, preserving Attouch–Wets
   convergence and tracking `pertAltProjSeqA` at cumulative block boundaries.
3. **Separated case ($A \cap B = \emptyset$)**: if $E, F$ are nonempty and disjoint and $(A, B)$ is
   not regular, then $(A, B)$ is not $d$-stable
   (`not_isDStablePair_of_not_isRegularPair_of_disjoint`).
4. **Algebraic interior, absorbing sets, Baire category, and Robinson–Ursescu bounded regularity**:
   `algInterior`, `IsAbsorbingSet`, `mem_algInterior_iff_isAbsorbingSet_sub`,
   `algInterior_eq_interior_of_convex_of_interior_nonempty`,
   `exists_interior_nonempty_of_iUnion_isClosed_eq_univ`, and
   `isBoundedlyRegularPair_of_zero_mem_interior_sub`.
5. **Intersecting case ($A \cap B \neq \emptyset$), main theorem, and bounded corollary**:
   `not_isDStablePair_of_not_isRegularPair_of_zero_notMem_interior_sub`,
   `not_isDStablePair_of_not_isBoundedlyRegularPair_of_inter_nonempty`,
   `isBoundedlyRegularPair_of_isDStablePair`,
   `isRegularPair_of_isDStablePair_of_inter_eq_empty_or_zero_notMem_interior_sub`,
   `isRegularPair_of_isDStablePair_of_isBounded`, and
   `isRegularPair_iff_isDStablePair_of_isBounded`.

## Main declarations

- `Papers.arxiv_2511_07953.inner_displacementVec_eq_of_mem_bestApproxLeft`,
  `Papers.arxiv_2511_07953.exists_lack_of_regularity_seq_of_disjoint`
- `Papers.arxiv_2511_07953.not_isDStablePair_of_not_isRegularPair_of_disjoint`,
  `Papers.arxiv_2511_07953.isRegularPair_of_isDStablePair_of_inter_eq_empty`
- `Papers.arxiv_2511_07953.algInterior`, `Papers.arxiv_2511_07953.IsAbsorbingSet`,
  `Papers.arxiv_2511_07953.mem_algInterior_iff_isAbsorbingSet_sub`,
  `Papers.arxiv_2511_07953.algInterior_eq_interior_of_convex_of_interior_nonempty`,
  `Papers.arxiv_2511_07953.exists_interior_nonempty_of_iUnion_isClosed_eq_univ`
- `Papers.arxiv_2511_07953.isBoundedlyRegularPair_of_zero_mem_interior_sub`,
  `Papers.arxiv_2511_07953.not_isDStablePair_of_not_isRegularPair_of_zero_notMem_interior_sub`,
  `Papers.arxiv_2511_07953.not_isDStablePair_of_not_isBoundedlyRegularPair_of_inter_nonempty`,
  `Papers.arxiv_2511_07953.not_isDStablePair_of_not_isRegularPair_of_isBounded_inter`
- `isBoundedlyRegularPair_of_isDStablePair`, `isRegularPair_of_isDStablePair_of_isBounded`,
  `isRegularPair_iff_isDStablePair_of_isBounded`,
  `isRegularPair_of_isDStablePair_of_inter_eq_empty_or_zero_notMem_interior_sub`

## Source correspondence

Anchored to `arXiv:2511.07953` (`alternatingBDDM-arxivmay2026.tex`, Sections 1 and 3):
`Theorem \ref{main theorem}`, `Corollary \ref{main corollary}`,
`Lemma \ref{lem: separated case}`, `Theorem \ref{th: separated case}`,
`Definition \ref{def: algebraic interior}`, `Fact \ref{fact: Baire}`, and
`Theorem \ref{th: general case}`.

## Formalization Notes

In `arXiv:2511.07953`, the proof of `Theorem \ref{th: general case}` (Theorem 3.7) invokes
`[BauschkeBorwein93, Corollary 4.5]` to deduce $0 \notin \mathrm{int}(A - B)$ from non-regularity
of $(A, B)$. When $A \cap B$ is unbounded, `[BauschkeBorwein93, Corollary 4.5]` characterizes
bounded regularity rather than global regularity on all of $H$. Consequently, `Theorem 3.7` and
`Theorem \ref{main theorem}` (Theorem A) yield `IsBoundedlyRegularPair A B` unconditionally and
`IsRegularPair A B` whenever $A \cap B = \emptyset$, $0 \notin \mathrm{int}(A - B)$, or
`bestApproxLeft A B` is bounded, while `Theorem \ref{th: separated case}` (Theorem 3.4) and
`Corollary \ref{main corollary}` (Corollary 1.3) hold verbatim as stated. See
`README.md#formalization-notes` for details and a Hilbert-space counterexample.
-/

@[expose] public section

open Filter Function Metric Set Topology Bornology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_07953

/-! ### 1. Separation by Displacement Vector and Lack of Regularity in the Disjoint Case -/

section NormedLineCombo
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem infDist_line_combo_le_right {S : Set H} (hS : S.Nonempty) (hconv : Convex ℝ S)
    {e x : H} (he : e ∈ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Metric.infDist ((1 - t) • e + t • x) S ≤ Metric.infDist x S := by
  rw [Metric.le_infDist hS]; intro s hs
  refine (Metric.infDist_le_dist_of_mem (hconv he hs (sub_nonneg.2 ht1) ht0 (by ring))).trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : (1 - t) • e + t • x - ((1 - t) • e + t • s) = t • (x - s) := by rw [smul_sub]; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg ht0]
  exact mul_le_of_le_one_left (norm_nonneg _) ht1

end NormedLineCombo

section LackOfRegularitySeparated
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem metricProj_add_smul_sub_self {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (x : H) {s : ℝ} (hs : 0 ≤ s) :
    metricProj C (metricProj C x + s • (x - metricProj C x)) = metricProj C x := by
  symm
  refine (eq_metricProj_iff_inner_le_zero hCne hCcl hCconv).2
    ⟨metricProj_mem hCne hCcl hCconv x, fun c hc ↦ ?_⟩
  rw [add_sub_cancel_left, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hs
    (((eq_metricProj_iff_inner_le_zero hCne hCcl hCconv).1 rfl).2 c hc)

/-- Separation of `A` and `B - {displacementVec A B}` by the linear functional `⟪displacementVec A
B, ·⟫`: for nonempty convex `A, B`, every `a ∈ A` and `b' ∈ B - {displacementVec A B}` satisfy
`⟪displacementVec A B, a⟫ ≤ ⟪displacementVec A B, b'⟫`. -/
theorem inner_displacementVec_le_of_mem {A B : Set H} (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    (hBne : B.Nonempty) (hBconv : Convex ℝ B) {a b' : H} (ha : a ∈ A)
    (hb' : b' ∈ B - {displacementVec A B}) :
    ⟪displacementVec A B, a⟫ ≤ ⟪displacementVec A B, b'⟫ := by
  let v := displacementVec A B
  rcases hb' with ⟨b, hb, _, rfl, rfl⟩
  have hvar := ((eq_metricProj_iff_inner_le_zero (hBne.sub hAne).closure isClosed_closure
    (hBconv.sub hAconv).closure).1 (displacementVec_def A B)).2
    (b - a) (subset_closure (Set.sub_mem_sub hb ha))
  have hsub : b - a - v = (b - v) - a := by abel
  rw [zero_sub, hsub, inner_neg_left, inner_sub_right] at hvar
  linarith

/-- The inner product `⟪displacementVec A B, ·⟫` is constant on `bestApproxLeft A B`. -/
theorem inner_displacementVec_eq_of_mem_bestApproxLeft {A B : Set H}
    (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B)
    (hBconv : Convex ℝ B) {a₁ a₂ : H}
    (ha₁ : a₁ ∈ bestApproxLeft A B) (ha₂ : a₂ ∈ bestApproxLeft A B) :
    ⟪displacementVec A B, a₁⟫ = ⟪displacementVec A B, a₂⟫ := by
  rw [bestApproxLeft_eq_inter_sub_displacementVec hAne hAconv hBne hBcl hBconv] at ha₁ ha₂
  exact le_antisymm
    (inner_displacementVec_le_of_mem hAne hAconv hBne hBconv ha₁.1 ha₂.2)
    (inner_displacementVec_le_of_mem hAne hAconv hBne hBconv ha₂.1 ha₁.2)

/-- Lack-of-regularity witness sequence in the separated case: if `A, B` are closed convex sets in
`H` whose best approximation sets `E = bestApproxLeft A B` and `F = bestApproxRight A B` are
nonempty and disjoint, and `(A, B)` is not regular, then there exist `ε₀ > 0`, a positive null
sequence `δ_seq`, and a sequence `w_seq` in the separating hyperplane `{w | ⟪v, w⟫ = ⟪v, a_bar⟫}`
(`a_bar ∈ E`) such that `ε₀ < infDist (w_seq n) E ≤ ε₀ + 1` and
`max (infDist (w_seq n) A) (infDist (w_seq n) (B - {v})) ≤ δ_seq n` for all `n`. -/
theorem exists_lack_of_regularity_seq_of_disjoint {A B : Set H}
    (hAcl : IsClosed A) (hAconv : Convex ℝ A) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (hEne : (bestApproxLeft A B).Nonempty) (hFne : (bestApproxRight A B).Nonempty)
    (hdisj : Disjoint (bestApproxLeft A B) (bestApproxRight A B))
    (hnotreg : ¬ IsRegularPair A B) :
    ∃ (ε₀ : ℝ) (δ_seq : ℕ → ℝ) (w_seq : ℕ → H),
      0 < ε₀ ∧ (∀ n, 0 < δ_seq n) ∧ Filter.Tendsto δ_seq Filter.atTop (nhds 0) ∧
      ∀ n : ℕ,
        (ε₀ < Metric.infDist (w_seq n) (bestApproxLeft A B) ∧
          Metric.infDist (w_seq n) (bestApproxLeft A B) ≤ ε₀ + 1) ∧
        max (Metric.infDist (w_seq n) A)
          (Metric.infDist (w_seq n) (B - {displacementVec A B})) ≤ δ_seq n ∧
        ∀ a_bar ∈ bestApproxLeft A B,
          ⟪displacementVec A B, w_seq n⟫ = ⟪displacementVec A B, a_bar⟫ := by
  let E := bestApproxLeft A B
  let v := displacementVec A B
  have hAne : A.Nonempty := hEne.mono fun _ h ↦ (mem_bestApproxLeft_iff.1 h).1
  have hBne : B.Nonempty := hFne.mono fun _ h ↦ (mem_bestApproxRight_iff.1 h).1
  have hBv_ne : (B - {v}).Nonempty := hBne.sub (Set.singleton_nonempty v)
  have hBv_cl : IsClosed (B - {v}) := by
    have heq : B - {v} = B + {-v} := by ext z; simp [Set.add_singleton, sub_eq_add_neg]
    rw [heq]; exact hBcl.add_right_of_isCompact isCompact_singleton
  have hBv_conv : Convex ℝ (B - {v}) := hBconv.sub (convex_singleton v)
  have hE_eq : E = A ∩ (B - {v}) :=
    bestApproxLeft_eq_inter_sub_displacementVec hAne hAconv hBne hBcl hBconv
  have hEcl : IsClosed E := isClosed_bestApproxLeft hAne hAcl hAconv hBne hBcl hBconv
  have hEconv : Convex ℝ E := convex_bestApproxLeft hAne hAconv hBne hBcl hBconv
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hemp : A ∩ B = ∅ := (disjoint_bestApprox_iff_inter_eq_empty hAcl hBcl).1 hdisj
    have hE_emp : bestApproxLeft A B = ∅ := by simp [E, hE_eq, hv0, Set.sub_singleton, hemp]
    exact Set.not_nonempty_empty (hE_emp ▸ hEne)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  rcases hEne with ⟨e₀, he₀⟩
  have hEne : E.Nonempty := ⟨e₀, he₀⟩
  let η : ℝ := ⟪v, e₀⟫
  have hη_eq : ∀ a_bar ∈ E, ⟪v, a_bar⟫ = η := fun a_bar ha ↦
    inner_displacementVec_eq_of_mem_bestApproxLeft hAne hAconv hBne hBcl hBconv ha he₀
  have hnotmod : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ δ : ℝ, 0 < δ → ∃ x : H,
      max (infDist x A) (infDist x (B - {v})) ≤ δ ∧ ε₁ < infDist x E := by
    rw [isRegularPair_iff] at hnotreg
    push Not at hnotreg
    exact hnotreg hAne hAcl hAconv hBne hBcl hBconv hEne hFne
  obtain ⟨ε₁, hε₁, hfail⟩ := hnotmod
  let ε₀ : ℝ := ε₁ / 3
  have hε₀ : 0 < ε₀ := by positivity
  have hex_w' : ∀ n : ℕ, ∃ x : H,
      max (infDist x A) (infDist x (B - {v})) ≤ 1 / ((n : ℝ) + 1) ∧ 3 * ε₀ < infDist x E := by
    intro n
    obtain ⟨x, hx1, hx2⟩ := hfail (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x, hx1, by dsimp [ε₀]; linarith⟩
  choose w'_seq hw'_dist hw'_far using hex_w'
  let hyp : Set H := {y : H | ⟪v, y⟫ = η}
  let w'' : ℕ → H := fun n ↦ metricProj hyp (w'_seq n)
  have hw''_inner : ∀ n, ⟪v, w'' n⟫ = η := fun n ↦ by
    dsimp [w'', hyp]
    rw [metricProj_hyperplane hv_ne η (w'_seq n), inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_pos hv_pos 2).ne', sub_sub_cancel]
  have hw''_err : ∀ n, ‖w'_seq n - w'' n‖ ≤
      max (infDist (w'_seq n) A) (infDist (w'_seq n) (B - {v})) := fun n ↦ by
    dsimp [w'', hyp]
    rw [metricProj_hyperplane hv_ne η (w'_seq n), sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      abs_div, abs_of_pos (pow_pos hv_pos 2), sq, div_mul_eq_div_div,
      div_mul_cancel₀ _ hv_pos.ne', div_le_iff₀ hv_pos, abs_le]
    have he₀_inter : e₀ ∈ A ∩ (B - {v}) := hE_eq ▸ he₀
    obtain ⟨he₀A, he₀Bv⟩ := he₀_inter
    constructor
    · suffices hlow : η - ⟪v, w'_seq n⟫ ≤ infDist (w'_seq n) (B - {v}) * ‖v‖ by
        have hm := mul_le_mul_of_nonneg_right
          (le_max_right (infDist (w'_seq n) A) (infDist (w'_seq n) (B - {v}))) hv_pos.le
        linarith
      rw [← div_le_iff₀ hv_pos, le_infDist hBv_ne]; intro b' hb'
      rw [div_le_iff₀ hv_pos, dist_eq_norm, norm_sub_rev, mul_comm]
      have hsep := inner_displacementVec_le_of_mem hAne hAconv hBne hBconv he₀A hb'
      have hcs := real_inner_le_norm v (b' - w'_seq n)
      rw [inner_sub_right] at hcs; dsimp [η]; linarith
    · suffices hhigh : ⟪v, w'_seq n⟫ - η ≤ infDist (w'_seq n) A * ‖v‖ by
        have hm := mul_le_mul_of_nonneg_right
          (le_max_left (infDist (w'_seq n) A) (infDist (w'_seq n) (B - {v}))) hv_pos.le
        linarith
      rw [← div_le_iff₀ hv_pos, le_infDist hAne]; intro a ha
      rw [div_le_iff₀ hv_pos, dist_eq_norm, mul_comm]
      have hsep := inner_displacementVec_le_of_mem hAne hAconv hBne hBconv ha he₀Bv
      have hcs := real_inner_le_norm v (w'_seq n - a)
      rw [inner_sub_right] at hcs; dsimp [η]; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε₀)
  have hN₀_inv : 1 / ((N₀ : ℝ) + 1) < ε₀ := by
    rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hε₀).1 hN₀]
  let u_seq : ℕ → H := fun n ↦ w'' (n + N₀)
  have hu_far : ∀ n, 2 * ε₀ < infDist (u_seq n) E := fun n ↦ by
    have htri := infDist_le_infDist_add_dist (x := w'_seq (n + N₀)) (y := u_seq n) (s := E)
    rw [dist_eq_norm] at htri
    have hle1 : 1 / (((n + N₀ : ℕ) : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    have herr := (hw''_err (n + N₀)).trans ((hw'_dist (n + N₀)).trans (hle1.trans_lt hN₀_inv).le)
    dsimp only [u_seq] at htri; linarith [hw'_far (n + N₀)]
  have hu_max : ∀ n, max (infDist (u_seq n) A) (infDist (u_seq n) (B - {v})) ≤
      2 / (((n + N₀ : ℕ) : ℝ) + 1) := fun n ↦ by
    have herr := (hw''_err (n + N₀)).trans (hw'_dist (n + N₀))
    have hdA := infDist_le_infDist_add_dist (x := u_seq n) (y := w'_seq (n + N₀)) (s := A)
    have hdB := infDist_le_infDist_add_dist (x := u_seq n) (y := w'_seq (n + N₀)) (s := B - {v})
    rw [dist_comm, dist_eq_norm] at hdA hdB
    dsimp only [u_seq] at hdA hdB ⊢
    have hA_le := (le_max_left (infDist (w'_seq (n + N₀)) A)
      (infDist (w'_seq (n + N₀)) (B - {v}))).trans (hw'_dist (n + N₀))
    have hB_le := (le_max_right (infDist (w'_seq (n + N₀)) A)
      (infDist (w'_seq (n + N₀)) (B - {v}))).trans (hw'_dist (n + N₀))
    have htwo : 1 / (((n + N₀ : ℕ) : ℝ) + 1) + 1 / (((n + N₀ : ℕ) : ℝ) + 1) =
        2 / (((n + N₀ : ℕ) : ℝ) + 1) := by ring
    refine max_le ?_ ?_ <;> linarith
  let e_seq : ℕ → H := fun n ↦ metricProj E (u_seq n)
  let t_seq : ℕ → ℝ := fun n ↦ min 1 ((ε₀ + 1) / infDist (u_seq n) E)
  let w_seq : ℕ → H := fun n ↦ (1 - t_seq n) • e_seq n + t_seq n • u_seq n
  let δ_seq : ℕ → ℝ := fun n ↦ max (infDist (w_seq n) A) (infDist (w_seq n) (B - {v}))
  have ht_bounds : ∀ n, 0 < t_seq n ∧ t_seq n ≤ 1 := fun n ↦ by
    have hD_pos : 0 < infDist (u_seq n) E := (by positivity : 0 < 2 * ε₀).trans (hu_far n)
    exact ⟨lt_min zero_lt_one (div_pos (by positivity) hD_pos), min_le_left _ _⟩
  have hw_distE : ∀ n, ε₀ < infDist (w_seq n) E ∧ infDist (w_seq n) E ≤ ε₀ + 1 := fun n ↦ by
    have hD_pos : 0 < infDist (u_seq n) E := (by positivity : 0 < 2 * ε₀).trans (hu_far n)
    obtain ⟨ht_pos, _⟩ := ht_bounds n
    have hw_eq : w_seq n = e_seq n + t_seq n • (u_seq n - e_seq n) := by
      dsimp [w_seq]; rw [sub_smul, one_smul, smul_sub]; abel
    have hproj : metricProj E (w_seq n) = e_seq n := by
      rw [hw_eq]; exact metricProj_add_smul_sub_self hEne hEcl hEconv (u_seq n) ht_pos.le
    have hinf : infDist (w_seq n) E = min (infDist (u_seq n) E) (ε₀ + 1) := by
      rw [← norm_sub_metricProj_eq_infDist hEne hEcl hEconv (w_seq n), hproj, hw_eq,
        add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
        norm_sub_metricProj_eq_infDist hEne hEcl hEconv (u_seq n)]
      conv_lhs => dsimp [t_seq]
      rcases le_total 1 ((ε₀ + 1) / infDist (u_seq n) E) with h1 | h1
      · rw [min_eq_left h1, one_mul]
        exact (min_eq_left (by linarith [(le_div_iff₀ hD_pos).1 h1])).symm
      · rw [min_eq_right h1, div_mul_cancel₀ _ hD_pos.ne']
        exact (min_eq_right (by linarith [(div_le_iff₀ hD_pos).1 h1])).symm
    rw [hinf]
    exact ⟨lt_min (by linarith [hu_far n]) (by linarith), min_le_right _ _⟩
  have hδ_le_u : ∀ n, δ_seq n ≤ 2 / (((n + N₀ : ℕ) : ℝ) + 1) := fun n ↦ by
    obtain ⟨ht_pos, ht_le1⟩ := ht_bounds n
    have he_mem : e_seq n ∈ A ∩ (B - {v}) := hE_eq ▸ metricProj_mem hEne hEcl hEconv (u_seq n)
    have hA := infDist_line_combo_le_right hAne hAconv he_mem.1 ht_pos.le ht_le1 (x := u_seq n)
    have hB := infDist_line_combo_le_right hBv_ne hBv_conv he_mem.2 ht_pos.le ht_le1 (x := u_seq n)
    exact (max_le_max hA hB).trans (hu_max n)
  have hδ_pos : ∀ n, 0 < δ_seq n := fun n ↦ by
    by_contra hle
    push Not at hle
    have hdA0 : infDist (w_seq n) A = 0 :=
      le_antisymm ((le_max_left _ _).trans hle) infDist_nonneg
    have hdB0 : infDist (w_seq n) (B - {v}) = 0 :=
      le_antisymm ((le_max_right _ _).trans hle) infDist_nonneg
    have hwE : w_seq n ∈ E := by
      rw [hE_eq]
      exact ⟨(hAcl.mem_iff_infDist_zero hAne).2 hdA0,
        (hBv_cl.mem_iff_infDist_zero hBv_ne).2 hdB0⟩
    linarith [(hw_distE n).1, infDist_zero_of_mem hwE]
  have hδ_lim : Tendsto δ_seq atTop (nhds 0) := by
    have hrhs : Tendsto (fun n : ℕ ↦ 2 / (((n + N₀ : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (2 : ℝ) * (((k : ℝ) + 1)⁻¹)) atTop (nhds (2 * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [mul_zero] at h1
      simpa only [div_eq_mul_inv, Function.comp_def] using h1.comp (tendsto_add_atTop_nat N₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun n ↦ (hδ_pos n).le) hδ_le_u
  refine ⟨ε₀, δ_seq, w_seq, hε₀, hδ_pos, hδ_lim, fun n ↦ ⟨hw_distE n, le_rfl, fun a_bar ha ↦ ?_⟩⟩
  rw [hη_eq a_bar ha]
  change ⟪v, (1 - t_seq n) • e_seq n + t_seq n • w'' (n + N₀)⟫ = η
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hη_eq (e_seq n) (metricProj_mem hEne hEcl hEconv (u_seq n)), hw''_inner (n + N₀)]
  ring

end LackOfRegularitySeparated

/-! ### 2. Block-Interleaved Attouch–Wets Perturbations and Trajectory Concatenation -/

section BlockCombinatorics

private def blockSum (n_seq m_seq : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ h ∈ Finset.range N, (n_seq h + m_seq h)

private theorem blockSum_zero (n_seq m_seq : ℕ → ℕ) : blockSum n_seq m_seq 0 = 0 := by
  simp [blockSum]

private theorem blockSum_succ (n_seq m_seq : ℕ → ℕ) (N : ℕ) :
    blockSum n_seq m_seq (N + 1) = blockSum n_seq m_seq N + (n_seq N + m_seq N) :=
  Finset.sum_range_succ _ N

private theorem blockSum_mono (n_seq m_seq : ℕ → ℕ) : Monotone (blockSum n_seq m_seq) :=
  monotone_nat_of_le_succ fun N ↦ by rw [blockSum_succ]; exact Nat.le_add_right _ _

private theorem blockSum_strictMono_of_pos {n_seq m_seq : ℕ → ℕ} (hn : ∀ h, 1 ≤ n_seq h) :
    StrictMono (blockSum n_seq m_seq) :=
  strictMono_nat_of_lt_succ fun N ↦ by rw [blockSum_succ]; have := hn N; omega

private theorem eq_of_mem_block_range {n_seq m_seq : ℕ → ℕ} {k h₁ h₂ : ℕ}
    (hk₁ : blockSum n_seq m_seq h₁ ≤ k ∧ k < blockSum n_seq m_seq (h₁ + 1))
    (hk₂ : blockSum n_seq m_seq h₂ ≤ k ∧ k < blockSum n_seq m_seq (h₂ + 1)) : h₁ = h₂ := by
  rcases lt_trichotomy h₁ h₂ with hlt | rfl | hgt
  · have : blockSum n_seq m_seq (h₁ + 1) ≤ blockSum n_seq m_seq h₂ := blockSum_mono n_seq m_seq hlt
    omega
  · rfl
  · have : blockSum n_seq m_seq (h₂ + 1) ≤ blockSum n_seq m_seq h₁ := blockSum_mono n_seq m_seq hgt
    omega

private noncomputable def blockInterleave {α : Type*} (C : α) (CHat : ℕ → α) (n_seq m_seq : ℕ → ℕ)
    (k : ℕ) : α := by
  classical
  exact if hk : ∃ h : ℕ, blockSum n_seq m_seq h + n_seq h ≤ k ∧
      k < blockSum n_seq m_seq (h + 1) then CHat hk.choose else C

private theorem blockInterleave_unperturbed {α : Type*} (C : α) (CHat : ℕ → α)
    (n_seq m_seq : ℕ → ℕ) (N j : ℕ) (hj : j < n_seq N) :
    blockInterleave C CHat n_seq m_seq (blockSum n_seq m_seq N + j) = C := by
  unfold blockInterleave; split_ifs with hk
  · obtain ⟨h, hh1, hh2⟩ := hk
    have hN : blockSum n_seq m_seq N ≤ blockSum n_seq m_seq N + j ∧
        blockSum n_seq m_seq N + j < blockSum n_seq m_seq (N + 1) := by rw [blockSum_succ]; omega
    have heq := eq_of_mem_block_range ⟨Nat.le_trans (Nat.le_add_right _ _) hh1, hh2⟩ hN
    subst heq; omega
  · rfl

private theorem blockInterleave_perturbed {α : Type*} (C : α) (CHat : ℕ → α)
    (n_seq m_seq : ℕ → ℕ) (N j : ℕ) (hj : j < m_seq N) :
    blockInterleave C CHat n_seq m_seq (blockSum n_seq m_seq N + n_seq N + j) = CHat N := by
  unfold blockInterleave
  have hN_mem : blockSum n_seq m_seq N + n_seq N ≤ blockSum n_seq m_seq N + n_seq N + j ∧
      blockSum n_seq m_seq N + n_seq N + j < blockSum n_seq m_seq (N + 1) := by
    rw [blockSum_succ]; omega
  split_ifs with hk
  · obtain ⟨hh1, hh2⟩ := hk.choose_spec
    rw [eq_of_mem_block_range ⟨Nat.le_trans (Nat.le_add_right _ _) hh1, hh2⟩
      ⟨Nat.le_trans (Nat.le_add_right _ _) hN_mem.1, hN_mem.2⟩]
  · exact absurd ⟨N, hN_mem⟩ hk

end BlockCombinatorics

section BlockAttouchWets
variable {H : Type*} [NormedAddCommGroup H]

private theorem boundedHausdorffEDist_self_zero (r : ℝ) (C : Set H) :
    boundedHausdorffEDist r C C = 0 := by
  rw [boundedHausdorffEDist_def, max_self, boundedExcess_def, setExcess_def]
  simp only [ENNReal.iSup_eq_zero]; exact fun _ hx ↦ Metric.infEDist_zero_of_mem hx.1

private theorem attouchWetsTendsto_const_set (C : Set H) : AttouchWetsTendsto (fun _ ↦ C) C := by
  rw [attouchWetsTendsto_iff]; intro r _; simp only [boundedHausdorffEDist_self_zero]
  exact tendsto_const_nhds

private theorem attouchWetsTendsto_blockInterleave {C : Set H} {CHat : ℕ → Set H}
    (haw : AttouchWetsTendsto CHat C) {n_seq : ℕ → ℕ} (m_seq : ℕ → ℕ) :
    AttouchWetsTendsto (blockInterleave C CHat n_seq m_seq) C := by
  rw [attouchWetsTendsto_iff] at haw ⊢; intro r hr; rw [Filter.tendsto_atTop']; intro U hU
  obtain ⟨H₀, hH₀⟩ := (Filter.tendsto_atTop'.1 (haw r hr)) U hU
  refine ⟨blockSum n_seq m_seq H₀, fun k hk ↦ ?_⟩; unfold blockInterleave; split_ifs with hex
  · obtain ⟨_, hh2⟩ := hex.choose_spec
    have hlt : H₀ < hex.choose + 1 := by
      by_contra hge; push Not at hge; have := blockSum_mono n_seq m_seq hge; omega
    exact hH₀ hex.choose (Nat.le_of_lt_succ hlt)
  · rw [boundedHausdorffEDist_self_zero]; exact mem_of_mem_nhds hU

end BlockAttouchWets

section BlockInterleaveProps
variable {H : Type*} [AddCommMonoid H] [SMul ℝ H] [TopologicalSpace H]

private theorem blockInterleave_props {C : Set H} {CHat : ℕ → Set H}
    (hC : C.Nonempty ∧ IsClosed C ∧ Convex ℝ C)
    (hCHat : ∀ h, (CHat h).Nonempty ∧ IsClosed (CHat h) ∧ Convex ℝ (CHat h))
    (n_seq m_seq : ℕ → ℕ) (k : ℕ) :
    (blockInterleave C CHat n_seq m_seq k).Nonempty ∧
      IsClosed (blockInterleave C CHat n_seq m_seq k) ∧
      Convex ℝ (blockInterleave C CHat n_seq m_seq k) := by
  unfold blockInterleave; split_ifs with hk; exacts [hCHat hk.choose, hC]

end BlockInterleaveProps

section BlockTrajectory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem pertAltProjSeqA_add_const_block {A_seq B_seq : ℕ → Set H} {A' B' : Set H}
    (q₀ : H) (K L : ℕ) (hA : ∀ j < L, A_seq (K + j) = A') (hB : ∀ j < L, B_seq (K + j) = B') :
    pertAltProjSeqA A_seq B_seq q₀ (K + L) =
      altProjIter A' B' L (pertAltProjSeqA A_seq B_seq q₀ K) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← Nat.add_assoc, pertAltProjSeqA_succ, altProjIter_succ',
      hA L (Nat.lt_succ_self L), hB L (Nat.lt_succ_self L),
      ih (fun j hj ↦ hA j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hB j (Nat.lt_succ_of_lt hj))]

private theorem pertAltProjSeqA_blockInterleave_succ (A B : Set H) (AHat BHat : ℕ → Set H)
    (n_seq m_seq : ℕ → ℕ) (q₀ : H) (N : ℕ) :
    let A_seq := blockInterleave A AHat n_seq m_seq
    let B_seq := blockInterleave B BHat n_seq m_seq
    pertAltProjSeqA A_seq B_seq q₀ (blockSum n_seq m_seq (N + 1)) =
      altProjIter (AHat N) (BHat N) (m_seq N)
        (altProjIter A B (n_seq N) (pertAltProjSeqA A_seq B_seq q₀ (blockSum n_seq m_seq N))) := by
  intro A_seq B_seq; rw [blockSum_succ, ← Nat.add_assoc]
  rw [pertAltProjSeqA_add_const_block q₀ (blockSum n_seq m_seq N + n_seq N) (m_seq N)
      (fun j hj ↦ blockInterleave_perturbed A AHat n_seq m_seq N j hj)
      (fun j hj ↦ blockInterleave_perturbed B BHat n_seq m_seq N j hj),
    pertAltProjSeqA_add_const_block q₀ (blockSum n_seq m_seq N) (n_seq N)
      (fun j hj ↦ blockInterleave_unperturbed A AHat n_seq m_seq N j hj)
      (fun j hj ↦ blockInterleave_unperturbed B BHat n_seq m_seq N j hj)]

private theorem not_tendsto_infDist_of_forall_steering_step {A B : Set H}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAconv : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    {ε : ℝ} (hε : 0 < ε) {η_seq : ℕ → ℝ} (hη_lim : Tendsto η_seq atTop (nhds 0))
    (hstep : ∀ (h : ℕ) (q_prev : H), ∃ (n_h m_h : ℕ) (r_h : ℝ) (AHat_h BHat_h : Set H),
      1 ≤ n_h ∧ ((h : ℝ) + 1) ≤ r_h ∧
      AHat_h.Nonempty ∧ IsClosed AHat_h ∧ Convex ℝ AHat_h ∧
      BHat_h.Nonempty ∧ IsClosed BHat_h ∧ Convex ℝ BHat_h ∧
      hausdorffEDist (A ∩ closedBall 0 r_h) AHat_h ≤ ENNReal.ofReal (η_seq h) ∧
      hausdorffEDist B BHat_h ≤ ENNReal.ofReal (η_seq h) ∧
      ε ≤ infDist (altProjIter AHat_h BHat_h m_h (altProjIter A B n_h q_prev))
        (bestApproxLeft A B))
    (hstab_all : ∀ A_seq B_seq : ℕ → Set H,
      (∀ n, (A_seq n).Nonempty ∧ IsClosed (A_seq n) ∧ Convex ℝ (A_seq n)) →
      (∀ n, (B_seq n).Nonempty ∧ IsClosed (B_seq n) ∧ Convex ℝ (B_seq n)) →
      AttouchWetsTendsto A_seq A → AttouchWetsTendsto B_seq B → ∀ a₀ : H,
        Tendsto (fun n ↦ infDist (pertAltProjSeqA A_seq B_seq a₀ (n + 1)) (bestApproxLeft A B))
          atTop (nhds 0)) : False := by
  choose step_n step_m step_r step_AHat step_BHat hstep_spec using hstep
  let q_seq : ℕ → H := Nat.rec 0 fun h q ↦
    altProjIter (step_AHat h q) (step_BHat h q) (step_m h q) (altProjIter A B (step_n h q) q)
  have hq_zero : q_seq 0 = 0 := rfl
  have hq_succ : ∀ h, q_seq (h + 1) =
      altProjIter (step_AHat h (q_seq h)) (step_BHat h (q_seq h)) (step_m h (q_seq h))
        (altProjIter A B (step_n h (q_seq h)) (q_seq h)) := fun _ ↦ rfl
  let n_seq : ℕ → ℕ := fun h ↦ step_n h (q_seq h)
  let m_seq : ℕ → ℕ := fun h ↦ step_m h (q_seq h)
  let r_seq : ℕ → ℝ := fun h ↦ step_r h (q_seq h)
  let AHat : ℕ → Set H := fun h ↦ step_AHat h (q_seq h)
  let BHat : ℕ → Set H := fun h ↦ step_BHat h (q_seq h)
  have hn_pos : ∀ h, 1 ≤ n_seq h := fun h ↦ (hstep_spec h (q_seq h)).1
  have hr_top : Tendsto r_seq atTop atTop :=
    tendsto_atTop_mono (fun h ↦ (hstep_spec h (q_seq h)).2.1)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hAHat_props : ∀ h, (AHat h).Nonempty ∧ IsClosed (AHat h) ∧ Convex ℝ (AHat h) := fun h ↦
    let s := (hstep_spec h (q_seq h)).2.2; ⟨s.1, s.2.1, s.2.2.1⟩
  have hBHat_props : ∀ h, (BHat h).Nonempty ∧ IsClosed (BHat h) ∧ Convex ℝ (BHat h) := fun h ↦
    let s := (hstep_spec h (q_seq h)).2.2.2.2.2; ⟨s.1, s.2.1, s.2.2.1⟩
  have hAHat_aw : AttouchWetsTendsto AHat A :=
    attouchWetsTendsto_of_hausdorffEDist_inter_closedBall_le hr_top hη_lim
      (fun h ↦ (hstep_spec h (q_seq h)).2.2.2.2.2.2.2.2.1)
  have hBHat_aw : AttouchWetsTendsto BHat B := by
    refine HausdorffTendsto.attouchWetsTendsto (hausdorffTendsto_iff.2 ?_)
    have h0 : Tendsto (fun h ↦ ENNReal.ofReal (η_seq h)) atTop (nhds 0) := by
      simpa using ENNReal.tendsto_ofReal hη_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ bot_le)
      fun h ↦ by rw [hausdorffEDist_comm]; exact (hstep_spec h (q_seq h)).2.2.2.2.2.2.2.2.2.1
  let A_seq := blockInterleave A AHat n_seq m_seq
  let B_seq := blockInterleave B BHat n_seq m_seq
  have hpert_eq : ∀ N : ℕ, pertAltProjSeqA A_seq B_seq 0 (blockSum n_seq m_seq N) = q_seq N := by
    intro N; induction N with
    | zero => rw [blockSum_zero, pertAltProjSeqA_zero, hq_zero]
    | succ N ih =>
      rw [pertAltProjSeqA_blockInterleave_succ A B AHat BHat n_seq m_seq 0 N, ih, hq_succ]
  have hlim := hstab_all A_seq B_seq
    (blockInterleave_props ⟨hAne, hAcl, hAconv⟩ hAHat_props n_seq m_seq)
    (blockInterleave_props ⟨hBne, hBcl, hBconv⟩ hBHat_props n_seq m_seq)
    (attouchWetsTendsto_blockInterleave hAHat_aw m_seq)
    (attouchWetsTendsto_blockInterleave hBHat_aw m_seq) 0
  let k_seq : ℕ → ℕ := fun N ↦ blockSum n_seq m_seq (N + 1) - 1
  have hk_succ : ∀ N, k_seq N + 1 = blockSum n_seq m_seq (N + 1) := fun N ↦ by
    dsimp [k_seq]
    have hpos : 1 ≤ blockSum n_seq m_seq (N + 1) := by rw [blockSum_succ]; have := hn_pos N; omega
    omega
  have hk_strict : StrictMono k_seq := fun N₁ N₂ hlt ↦ by
    have hbs : blockSum n_seq m_seq (N₁ + 1) < blockSum n_seq m_seq (N₂ + 1) :=
      blockSum_strictMono_of_pos hn_pos (Nat.add_lt_add_right hlt 1)
    have h1 := hk_succ N₁; have h2 := hk_succ N₂; omega
  have hsub_lim : Tendsto (fun N ↦ infDist (q_seq (N + 1)) (bestApproxLeft A B))
      atTop (nhds 0) :=
    (hlim.comp hk_strict.tendsto_atTop).congr fun N ↦ by
      dsimp only [Function.comp_def]; rw [hk_succ N, hpert_eq (N + 1)]
  have hge : ∀ N, ε ≤ infDist (q_seq (N + 1)) (bestApproxLeft A B) := fun N ↦ by
    rw [hq_succ]; exact (hstep_spec N (q_seq N)).2.2.2.2.2.2.2.2.2.2
  linarith [ge_of_tendsto hsub_lim (Eventually.of_forall hge)]

end BlockTrajectory

/-! ### 3. Converse Theorem in the Disjoint Case ($A \cap B = \emptyset$) -/

section SeparatedCase
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem not_isDStablePair_of_not_isRegularPair_of_disjoint_zero_mem {A B : Set H}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAconv : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (h0E : (0 : H) ∈ bestApproxLeft A B) (hFne : (bestApproxRight A B).Nonempty)
    (hdisj : Disjoint (bestApproxLeft A B) (bestApproxRight A B))
    (hnotreg : ¬ IsRegularPair A B) : ¬ IsDStablePair A B := by
  intro hstab
  let E := bestApproxLeft A B; let v := displacementVec A B
  have hEne : E.Nonempty := ⟨0, h0E⟩
  have hE_eq : E = A ∩ (B - {v}) :=
    bestApproxLeft_eq_inter_sub_displacementVec hAne hAconv hBne hBcl hBconv
  have hEcl : IsClosed E := isClosed_bestApproxLeft hAne hAcl hAconv hBne hBcl hBconv
  have hEconv : Convex ℝ E := convex_bestApproxLeft hAne hAconv hBne hBcl hBconv
  have hBv_ne : (B - {v}).Nonempty := hBne.sub (Set.singleton_nonempty v)
  have hBv_cl : IsClosed (B - {v}) := by
    have heq : B - {v} = B + {-v} := by ext z; simp [Set.add_singleton, sub_eq_add_neg]
    rw [heq]; exact hBcl.add_right_of_isCompact isCompact_singleton
  have hBv_conv : Convex ℝ (B - {v}) := hBconv.sub (convex_singleton v)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hemp : A ∩ B = ∅ := (disjoint_bestApprox_iff_inter_eq_empty hAcl hBcl).1 hdisj
    have hE_emp : E = ∅ := by simp [hE_eq, hv0, Set.sub_singleton, hemp]
    exact Set.not_nonempty_empty (hE_emp ▸ hEne)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  let u : H := -(‖v‖⁻¹ • v)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  let f : StrongDual ℝ H := InnerProductSpace.toDual ℝ H u
  have hf_norm : ‖f‖ = 1 := by dsimp [f]; rw [LinearIsometryEquiv.norm_map, hu_norm]
  have hf_symm : (InnerProductSpace.toDual ℝ H).symm f = u :=
    LinearIsometryEquiv.symm_apply_apply _ u
  have hf_apply : ∀ x : H, f x = -(‖v‖⁻¹ * ⟪v, x⟫) := fun x ↦ by
    change ⟪u, x⟫ = -(‖v‖⁻¹ * ⟪v, x⟫); dsimp [u]; rw [inner_neg_left, real_inner_smul_left]
  have hv_smul_u : ‖v‖ • u = -v := by
    dsimp [u]; rw [smul_neg, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  obtain ⟨h0A, h0Bv⟩ : (0 : H) ∈ A ∩ (B - {v}) := hE_eq ▸ h0E
  have hf_A : ∀ a ∈ A, 0 ≤ f a := fun a ha ↦ by
    have hle := inner_displacementVec_le_of_mem hAne hAconv hBne hBconv ha h0Bv
    rw [inner_zero_right] at hle; rw [hf_apply, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hv_pos.le) hle
  have hf_B : ∀ b ∈ B, f b ≤ 0 - ‖v‖ := fun b hb ↦ by
    have hle := inner_displacementVec_le_of_mem hAne hAconv hBne hBconv h0A
      (Set.sub_mem_sub hb (Set.mem_singleton v))
    rw [inner_zero_right, inner_sub_right, real_inner_self_eq_norm_sq, sub_nonneg] at hle
    rw [hf_apply, zero_sub, neg_le_neg_iff, sq] at *
    calc ‖v‖ = ‖v‖⁻¹ * (‖v‖ * ‖v‖) := by field_simp [hv_pos.ne']
      _ ≤ ‖v‖⁻¹ * ⟪v, b⟫ := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hv_pos.le)
  have hf_E : ∀ e ∈ E, f e = 0 := fun e he ↦ by
    have heq := inner_displacementVec_eq_of_mem_bestApproxLeft hAne hAconv hBne hBcl hBconv he h0E
    rw [inner_zero_right] at heq; rw [hf_apply, heq, mul_zero, neg_zero]
  obtain ⟨ε₀', δ_seq', w_seq', hε₀', hδ_pos', hδ_lim', hw_spec'⟩ :=
    exists_lack_of_regularity_seq_of_disjoint hAcl hAconv hBcl hBconv hEne hFne hdisj hnotreg
  let ε : ℝ := ε₀' / 4
  have hε : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hδ_lim') ε hε
  let δ_seq : ℕ → ℝ := fun h ↦ δ_seq' (h + N₀)
  let w_seq : ℕ → H := fun h ↦ w_seq' (h + N₀)
  have hδ_pos : ∀ h, 0 < δ_seq h := fun h ↦ hδ_pos' (h + N₀)
  have hδ_le_ε : ∀ h, δ_seq h ≤ ε := fun h ↦ by
    have hlt := hN₀ (h + N₀) (Nat.le_add_left N₀ h)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos h)] at hlt; exact hlt.le
  have hη_lim : Tendsto (fun h ↦ 3 * δ_seq h) atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (3 : ℝ))).mul (hδ_lim'.comp (tendsto_add_atTop_nat N₀))
  have hstab_inf := (isDStablePair_iff_infDist.1 hstab).2.2.2.2.2.2.2.2
  have hunpert_lim : ∀ q : H,
      Tendsto (fun k ↦ infDist (altProjIter A B (k + 1) q) E) atTop (nhds 0) := fun q ↦ by
    simpa only [pertAltProjSeqA_const, altProjSeqA_def] using
      (hstab_inf (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ ⟨hAne, hAcl, hAconv⟩)
        (fun _ ↦ ⟨hBne, hBcl, hBconv⟩) (attouchWetsTendsto_const_set A)
        (attouchWetsTendsto_const_set B) q).1
  refine not_tendsto_infDist_of_forall_steering_step hAne hAcl hAconv hBne hBcl hBconv
    hε hη_lim (fun h q_prev ↦ ?_) (fun A_s B_s hAs hBs hAaw hBaw a₀ ↦
      (hstab_inf A_s B_s hAs hBs hAaw hBaw a₀).1)
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 (hunpert_lim q_prev)) ε hε
  let n_h : ℕ := k + 1; let pTilde : H := altProjIter A B n_h q_prev
  have hpTilde_dist : infDist pTilde E < ε := by
    have hlt := hk k le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at hlt
  let p_h : H := metricProj E pTilde
  have hp_E : p_h ∈ E := metricProj_mem hEne hEcl hEconv pTilde
  have hp_dist : ‖pTilde - p_h‖ ≤ ε :=
    (norm_sub_metricProj_eq_infDist hEne hEcl hEconv pTilde).trans_le hpTilde_dist.le
  obtain ⟨⟨hw_far, _⟩, hw_max, hw_hyp⟩ := hw_spec' (h + N₀)
  let aTilde_h : H := metricProj A (w_seq h)
  have haTilde_A : aTilde_h ∈ A := metricProj_mem hAne hAcl hAconv (w_seq h)
  have haTilde_dist : ‖w_seq h - aTilde_h‖ ≤ δ_seq h :=
    (norm_sub_metricProj_eq_infDist hAne hAcl hAconv (w_seq h)).trans_le
      ((le_max_left _ _).trans hw_max)
  let b'_h : H := metricProj (B - {v}) (w_seq h)
  have hb'_mem : b'_h ∈ B - {v} := metricProj_mem hBv_ne hBv_cl hBv_conv (w_seq h)
  have hb'_dist : ‖w_seq h - b'_h‖ ≤ δ_seq h :=
    (norm_sub_metricProj_eq_infDist hBv_ne hBv_cl hBv_conv (w_seq h)).trans_le
      ((le_max_right _ _).trans hw_max)
  let r_h : ℝ := max (max ‖p_h‖ ‖aTilde_h‖) ((h : ℝ) + 1)
  have hr_ge_h : ((h : ℝ) + 1) ≤ r_h := le_max_right _ _
  have hr_ge_one : 1 ≤ r_h :=
    (by linarith [Nat.cast_nonneg (α := ℝ) h] : (1 : ℝ) ≤ (h : ℝ) + 1).trans hr_ge_h
  let A_h : Set H := A ∩ closedBall 0 r_h
  have hp_Ah : p_h ∈ A_h := ⟨hp_E.1, mem_closedBall.2 (by
    rw [dist_zero_right]; exact (le_max_left ‖p_h‖ ‖aTilde_h‖).trans (le_max_left _ _))⟩
  have haTilde_Ah : aTilde_h ∈ A_h := ⟨haTilde_A, mem_closedBall.2 (by
    rw [dist_zero_right]; exact (le_max_right ‖p_h‖ ‖aTilde_h‖).trans (le_max_left _ _))⟩
  have hpw_ne : p_h ≠ w_seq h := fun heq ↦ by
    have h0 : infDist (w_seq h) E = 0 := heq ▸ infDist_zero_of_mem hp_E; linarith [hw_far]
  have hfw : f (w_seq h) = 0 := by
    have hw0 := hw_hyp 0 h0E; rw [inner_zero_right] at hw0
    change ⟪v, w_seq h⟫ = 0 at hw0; rw [hf_apply, hw0, mul_zero, neg_zero]
  have hpB_mem : (closedBall (p_h - ‖v‖ • (InnerProductSpace.toDual ℝ H).symm f) (δ_seq h) ∩
      B).Nonempty := by
    rw [hf_symm, hv_smul_u, sub_neg_eq_add]
    have hp_inter : p_h ∈ A ∩ (B - {v}) := hE_eq ▸ hp_E
    rcases hp_inter.2 with ⟨b₀, hb₀, _, rfl, hsub⟩; dsimp only at hsub
    have hb₀_eq : p_h + v = b₀ := by rw [← hsub]; abel
    exact ⟨b₀, hb₀_eq ▸ mem_closedBall_self (hδ_pos h).le, hb₀⟩
  have hwB_mem : (closedBall (w_seq h - ‖v‖ • (InnerProductSpace.toDual ℝ H).symm f) (δ_seq h) ∩
      B).Nonempty := by
    rw [hf_symm, hv_smul_u, sub_neg_eq_add]
    rcases hb'_mem with ⟨b₁, hb₁, _, rfl, hsub⟩; dsimp only at hsub
    have hdiff : b₁ - (w_seq h + v) = -(w_seq h - b'_h) := by rw [← hsub]; abel
    exact ⟨b₁, mem_closedBall.2 (by rw [dist_eq_norm, hdiff, norm_neg]; exact hb'_dist), hb₁⟩
  obtain ⟨m_h, AHat_h, BHat_h, hAH_ne, hAH_cl, hAH_cv, hBH_ne, hBH_cl, hBH_cv,
      hAH_hd, hBH_hd, _, hwTilde⟩ :=
    exists_perturbed_sets_steering_iterations ⟨p_h, hp_Ah⟩
      (hAcl.inter isClosed_closedBall) (hAconv.inter (convex_closedBall 0 r_h))
      hBne hBcl hBconv hf_norm hv_pos.le hr_ge_one (hδ_pos h)
      hf_B (fun a ha ↦ hf_A a ha.1) inter_subset_right (hf_E p_h hp_E) hfw hpw_ne
      ⟨p_h, mem_closedBall_self (hδ_pos h).le, hp_Ah⟩
      ⟨aTilde_h, mem_closedBall.2 (by rwa [dist_comm, dist_eq_norm]), haTilde_Ah⟩ hpB_mem hwB_mem
  refine ⟨n_h, m_h, r_h, AHat_h, BHat_h, Nat.le_add_left 1 k, hr_ge_h,
    hAH_ne, hAH_cl, hAH_cv, hBH_ne, hBH_cl, hBH_cv, hAH_hd, hBH_hd, ?_⟩
  let wTilde := altProjIter AHat_h BHat_h m_h p_h
  let q_next := altProjIter AHat_h BHat_h m_h pTilde
  have hwTilde_w : ‖wTilde - w_seq h‖ ≤ ε := by
    have hm := hwTilde.1; rw [mem_closedBall, dist_eq_norm] at hm; exact hm.trans (hδ_le_ε h)
  have hq_wTilde : ‖q_next - wTilde‖ ≤ ε :=
    (norm_altProjIter_sub_le hAH_ne hAH_cl hAH_cv hBH_ne hBH_cl hBH_cv m_h pTilde p_h).trans hp_dist
  have hq_w : ‖q_next - w_seq h‖ ≤ 2 * ε :=
    (norm_sub_le_norm_sub_add_norm_sub q_next wTilde (w_seq h)).trans (by linarith)
  have htri := infDist_le_infDist_add_dist (x := w_seq h) (y := q_next) (s := E)
  rw [dist_comm, dist_eq_norm] at htri
  have hw_far' : 4 * ε < infDist (w_seq h) E := by dsimp [ε]; linarith [hw_far]
  linarith

/-- Converse regularity theorem in the separated case: if `A, B` are nonempty closed convex sets in
`H` whose best approximation sets `bestApproxLeft A B` and `bestApproxRight A B` are nonempty and
disjoint, and `(A, B)` is not regular, then `(A, B)` is not $d$-stable. -/
theorem not_isDStablePair_of_not_isRegularPair_of_disjoint {A B : Set H}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAconv : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (hEne : (bestApproxLeft A B).Nonempty) (hFne : (bestApproxRight A B).Nonempty)
    (hdisj : Disjoint (bestApproxLeft A B) (bestApproxRight A B))
    (hnotreg : ¬ IsRegularPair A B) : ¬ IsDStablePair A B := by
  obtain ⟨e₀, he₀⟩ := hEne; rw [← isDStablePair_add_singleton_iff (-e₀)]
  have h0E : (0 : H) ∈ bestApproxLeft (A + {-e₀}) (B + {-e₀}) := by
    rw [bestApproxLeft_add_singleton]; exact ⟨e₀, he₀, -e₀, rfl, add_neg_cancel e₀⟩
  have hFne' : (bestApproxRight (A + {-e₀}) (B + {-e₀})).Nonempty := by
    rw [bestApproxRight_add_singleton]; exact hFne.add (Set.singleton_nonempty (-e₀))
  have hdisj' : Disjoint (bestApproxLeft (A + {-e₀}) (B + {-e₀}))
      (bestApproxRight (A + {-e₀}) (B + {-e₀})) := by
    rw [bestApproxLeft_add_singleton, bestApproxRight_add_singleton, Set.disjoint_left]
    rintro _ ⟨a, haE, _, rfl, rfl⟩ ⟨b, hbF, _, rfl, h_eq⟩; dsimp only at h_eq
    exact Set.disjoint_left.1 hdisj haE ((add_right_cancel h_eq).symm ▸ hbF)
  exact not_isDStablePair_of_not_isRegularPair_of_disjoint_zero_mem
    (hAne.add (Set.singleton_nonempty (-e₀))) (hAcl.add_right_of_isCompact isCompact_singleton)
    (hAconv.add (convex_singleton (-e₀))) (hBne.add (Set.singleton_nonempty (-e₀)))
    (hBcl.add_right_of_isCompact isCompact_singleton) (hBconv.add (convex_singleton (-e₀)))
    h0E hFne' hdisj' (by rwa [isRegularPair_add_singleton_iff])

/-- Contrapositive in the disjoint case: if `A ∩ B = ∅` and `(A, B)` is $d$-stable, then `(A, B)` is
regular. -/
theorem isRegularPair_of_isDStablePair_of_inter_eq_empty {A B : Set H}
    (hemp : A ∩ B = ∅) (hstab : IsDStablePair A B) : IsRegularPair A B := by
  obtain ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hEne, hFne, _⟩ :=
    isDStablePair_iff_infDist.1 hstab
  by_contra hnotreg
  exact not_isDStablePair_of_not_isRegularPair_of_disjoint hAne hAcl hAconv hBne hBcl hBconv
    hEne hFne ((disjoint_bestApprox_iff_inter_eq_empty hAcl hBcl).2 hemp) hnotreg hstab

end SeparatedCase

/-! ### 4. Algebraic Interior, Absorbing Sets, Baire Category, and Bounded Regularity -/

section AlgInteriorAndAbsorbing
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Algebraic interior $\mathrm{alg\,int}\,C$ of a subset `C` of a normed space: points `c ∈ C`
from which every unit direction `u` admits a half-open segment `[c, c + ε • u) ⊆ C` (`ε > 0`). -/
def algInterior (C : Set H) : Set H :=
  {c ∈ C | ∀ u : H, ‖u‖ = 1 → ∃ ε : ℝ, 0 < ε ∧ (segment ℝ c (c + ε • u) \ {c + ε • u}) ⊆ C}

/-- Definitional unfolding of `algInterior`. -/
theorem algInterior_def (C : Set H) :
    algInterior C =
      {c ∈ C | ∀ u : H, ‖u‖ = 1 → ∃ ε : ℝ, 0 < ε ∧
        (segment ℝ c (c + ε • u) \ {c + ε • u}) ⊆ C} := rfl

/-- Membership characterization of `algInterior`. -/
@[simp, grind =] theorem mem_algInterior_iff {C : Set H} {c : H} :
    c ∈ algInterior C ↔
      c ∈ C ∧ ∀ u : H, ‖u‖ = 1 → ∃ ε : ℝ, 0 < ε ∧
        (segment ℝ c (c + ε • u) \ {c + ε • u}) ⊆ C := Iff.rfl

/-- Parameterized half-open ray characterization of `algInterior`. -/
theorem mem_algInterior_iff_Ico {C : Set H} {c : H} :
    c ∈ algInterior C ↔
      c ∈ C ∧ ∀ u : H, ‖u‖ = 1 → ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ico (0 : ℝ) ε, c + t • u ∈ C := by
  rw [mem_algInterior_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun u hu ↦ exists_congr fun ε ↦
    and_congr_right fun hε ↦ ⟨fun hsub t ⟨ht0, htε⟩ ↦ ?_, fun hray y ⟨hy_seg, hy_ne⟩ ↦ ?_⟩
  · refine hsub ⟨?_, ?_⟩
    · refine ⟨1 - t / ε, t / ε, sub_nonneg.2 ((div_le_one hε).2 htε.le),
        div_nonneg ht0 hε.le, sub_add_cancel 1 (t / ε), ?_⟩
      rw [smul_add, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hε.ne']
      abel
    · intro heq
      rw [Set.mem_singleton_iff] at heq
      have hsub0 : (ε - t) • u = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.2 ((add_left_cancel heq).symm)
      have hnorm : |ε - t| = 0 := by
        have h1 := congrArg norm hsub0
        rwa [norm_smul, Real.norm_eq_abs, hu, mul_one, norm_zero] at h1
      linarith [abs_eq_zero.1 hnorm]
  · rcases hy_seg with ⟨a, b, ha, hb, hab, rfl⟩
    have hpt : a • c + b • (c + ε • u) = c + (b * ε) • u := by
      have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
      rw [ha_eq, smul_add, sub_smul, one_smul, smul_smul]
      abel
    rw [hpt] at hy_ne ⊢
    have hb_lt1 : b < 1 := by
      refine lt_of_le_of_ne (by linarith) fun hb1 ↦ hy_ne ?_
      rw [Set.mem_singleton_iff, hb1, one_mul]
    exact hray (b * ε) ⟨mul_nonneg hb hε.le, by nlinarith⟩

/-- Absorbing set predicate: `C` absorbs every `x : H` via `x ∈ t • C` for all `t > α` (`α > 0`). -/
def IsAbsorbingSet (C : Set H) : Prop :=
  ∀ x : H, ∃ α : ℝ, 0 < α ∧ ∀ t : ℝ, α < t → x ∈ t • C

/-- Definitional unfolding of `IsAbsorbingSet`. -/
theorem isAbsorbingSet_def (C : Set H) :
    IsAbsorbingSet C = (∀ x : H, ∃ α : ℝ, 0 < α ∧ ∀ t : ℝ, α < t → x ∈ t • C) := rfl

/-- Equivalence characterization of `IsAbsorbingSet`. -/
@[simp, grind =] theorem isAbsorbingSet_iff {C : Set H} :
    IsAbsorbingSet C ↔ ∀ x : H, ∃ α : ℝ, 0 < α ∧ ∀ t : ℝ, α < t → x ∈ t • C := Iff.rfl

/-- Equivalence between `x ∈ algInterior C` and `IsAbsorbingSet (C - {x})`. -/
theorem mem_algInterior_iff_isAbsorbingSet_sub {C : Set H} {x : H} :
    x ∈ algInterior C ↔ IsAbsorbingSet (C - {x}) := by
  rw [mem_algInterior_iff_Ico, isAbsorbingSet_iff]
  constructor
  · rintro ⟨hxC, hray⟩ y
    rcases eq_or_ne y 0 with rfl | hy_ne
    · refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
      have h0 : (0 : H) ∈ C - {x} := ⟨x, hxC, x, rfl, sub_self x⟩
      exact ⟨0, h0, smul_zero t⟩
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
      let u : H := ‖y‖⁻¹ • y
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy_pos.le),
          inv_mul_cancel₀ hy_pos.ne']
      obtain ⟨ε, hε, hε_ray⟩ := hray u hu_norm
      refine ⟨‖y‖ / ε, div_pos hy_pos hε, fun t ht ↦ ?_⟩
      have ht_pos : 0 < t := (div_pos hy_pos hε).trans ht
      have hs_lt : ‖y‖ / t < ε := by
        rw [div_lt_iff₀ ht_pos]
        exact (div_lt_iff₀ hε).1 ht |>.trans_eq (mul_comm _ _)
      have hmemC : x + (‖y‖ / t) • u ∈ C := hε_ray (‖y‖ / t) ⟨by positivity, hs_lt⟩
      have hmem_sub : (‖y‖ / t) • u ∈ C - {x} :=
        ⟨x + (‖y‖ / t) • u, hmemC, x, rfl, add_sub_cancel_left x _⟩
      refine ⟨(‖y‖ / t) • u, hmem_sub, ?_⟩
      dsimp [u]
      rw [smul_smul, smul_smul]
      have hcoef : t * (‖y‖ / t) * ‖y‖⁻¹ = 1 := by field_simp [ht_pos.ne', hy_pos.ne']
      rw [hcoef, one_smul]
  · intro habs
    have hxC : x ∈ C := by
      obtain ⟨α, hα, h0⟩ := habs 0
      have ht_pos : 0 < α + 1 := by linarith
      rcases h0 (α + 1) (lt_add_one α) with ⟨z, ⟨c, hc, x', hx', hcz⟩, htz⟩
      rw [Set.mem_singleton_iff] at hx'
      dsimp only at hcz htz
      have hz0 : z = 0 := (smul_eq_zero.1 htz).resolve_left ht_pos.ne'
      have hcx : c = x := by rw [hx'] at hcz; exact sub_eq_zero.1 (hcz.trans hz0)
      exact hcx ▸ hc
    refine ⟨hxC, fun u hu ↦ ?_⟩
    obtain ⟨α, hα, hu_abs⟩ := habs u
    refine ⟨α⁻¹, inv_pos.2 hα, fun t ⟨ht0, ht_lt⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa using hxC
    · have ht_inv_gt : α < t⁻¹ := (lt_inv_comm₀ ht_pos hα).1 ht_lt
      rcases hu_abs t⁻¹ ht_inv_gt with ⟨z, ⟨c, hc, x', hx', hcz⟩, htz⟩
      rw [Set.mem_singleton_iff] at hx'
      dsimp only at hcz htz
      have htu : t • u = c - x := by
        rw [hx'] at hcz
        rw [← htz, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, hcz]
      have heq : x + t • u = c := by rw [htu]; abel
      exact heq ▸ hc

/-- If `C` is convex and `interior C` is nonempty, then `algInterior C = interior C`. -/
theorem algInterior_eq_interior_of_convex_of_interior_nonempty {C : Set H}
    (hconv : Convex ℝ C) (hint : (interior C).Nonempty) :
    algInterior C = interior C := by
  refine Subset.antisymm (fun c hc ↦ ?_) (fun c hc ↦ ?_)
  · obtain ⟨y, hy⟩ := hint
    rcases eq_or_ne c y with rfl | hcy
    · exact hy
    · obtain ⟨_, hray⟩ := mem_algInterior_iff_Ico.1 hc
      have hd_pos : 0 < ‖c - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hcy)
      let u : H := ‖c - y‖⁻¹ • (c - y)
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le),
          inv_mul_cancel₀ hd_pos.ne']
      obtain ⟨ε, hε, hε_ray⟩ := hray u hu_norm
      let t₀ : ℝ := ε / 2
      have ht₀_pos : 0 < t₀ := half_pos hε
      have hzC : c + t₀ • u ∈ C := hε_ray t₀ ⟨ht₀_pos.le, half_lt_self hε⟩
      let den : ℝ := ‖c - y‖ + t₀
      have hden_pos : 0 < den := by positivity
      have hcombo := hconv.combo_interior_self_mem_interior hy hzC
        (a := t₀ / den) (b := ‖c - y‖ / den) (div_pos ht₀_pos hden_pos)
        (div_nonneg hd_pos.le hden_pos.le) (by dsimp [den]; field_simp [hden_pos.ne']; ring)
      have hsum : (t₀ / den) • y + (‖c - y‖ / den) • (c + t₀ • u) = c := by
        have htu : (‖c - y‖ / den) • (t₀ • u) = (t₀ / den) • (c - y) := by
          dsimp [u]
          rw [smul_smul, smul_smul]
          congr 1
          field_simp [hd_pos.ne', hden_pos.ne']
        rw [smul_add, htu, smul_sub]
        have hcy_add : (t₀ / den) • y + ((‖c - y‖ / den) • c + ((t₀ / den) • c - (t₀ / den) • y)) =
            (‖c - y‖ / den + t₀ / den) • c := by
          rw [add_smul]; abel
        rw [hcy_add]
        have h1 : ‖c - y‖ / den + t₀ / den = 1 := by dsimp [den]; field_simp [hden_pos.ne']
        rw [h1, one_smul]
      rwa [hsum] at hcombo
  · rw [mem_algInterior_iff_Ico]
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
    refine ⟨interior_subset hc, fun u hu ↦ ⟨ε, hε, fun t ⟨ht0, htε⟩ ↦ hball ?_⟩⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht0, hu, mul_one]
    exact htε

end AlgInteriorAndAbsorbing

section BaireCorollary

/-- Baire category corollary for complete nonempty metric spaces: if a countable union of closed
sets covers `X`, at least one of them has nonempty interior. -/
theorem exists_interior_nonempty_of_iUnion_isClosed_eq_univ
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {F : ℕ → Set X} (hFcl : ∀ n, IsClosed (F n)) (hFcov : (⋃ n, F n) = Set.univ) :
    ∃ n : ℕ, (interior (F n)).Nonempty :=
  nonempty_interior_of_iUnion_of_closed hFcl hFcov

end BaireCorollary

section RobinsonUrsescuBoundedRegularity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem add_singleton_sub_add_singleton {G : Type*} [AddGroup G] (A B : Set G) (c : G) :
    (A + {c}) - (B + {c}) = A - B := by
  ext x; constructor
  · rintro ⟨_, ⟨a, ha, c₁, hc₁, rfl⟩, _, ⟨b, hb, c₂, hc₂, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hc₁ hc₂
    dsimp only; rw [hc₁, hc₂]
    exact ⟨a, ha, b, hb, (add_sub_add_right_eq_sub a b c).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a + c, ⟨a, ha, c, rfl, rfl⟩, b + c, ⟨b, hb, c, rfl, rfl⟩,
      add_sub_add_right_eq_sub a b c⟩

private theorem isBoundedlyRegularPair_of_zero_mem_inter_and_interior_sub {A B : Set H}
    (hAcl : IsClosed A) (hAconv : Convex ℝ A) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (h0A : (0 : H) ∈ A) (h0B : (0 : H) ∈ B) (hint : (0 : H) ∈ interior (A - B)) :
    IsBoundedlyRegularPair A B := by
  have hAne : A.Nonempty := ⟨0, h0A⟩
  have hBne : B.Nonempty := ⟨0, h0B⟩; have hAB : (A ∩ B).Nonempty := ⟨0, h0A, h0B⟩
  let M : ℕ → Set H := fun n ↦
    (A ∩ closedBall 0 ((n : ℝ) + 1)) - (B ∩ closedBall 0 ((n : ℝ) + 1))
  have hMcl : ∀ n, IsClosed (M n) := fun n ↦
    isClosed_sub_of_isClosed_convex_isBounded
      (hAcl.inter isClosed_closedBall) (hAconv.inter (convex_closedBall 0 _))
      (isBounded_closedBall.subset inter_subset_right)
      (hBcl.inter isClosed_closedBall) (hBconv.inter (convex_closedBall 0 _))
  have hMcov_AB : A - B ⊆ ⋃ n, M n := by
    rintro _ ⟨a, ha, b, hb, rfl⟩; obtain ⟨n, hn⟩ := exists_nat_gt (max ‖a‖ ‖b‖)
    refine Set.mem_iUnion.2 ⟨n, Set.sub_mem_sub ⟨ha, mem_closedBall.2 ?_⟩ ⟨hb, mem_closedBall.2 ?_⟩⟩
    · rw [dist_zero_right]; linarith [le_max_left ‖a‖ ‖b‖]
    · rw [dist_zero_right]; linarith [le_max_right ‖a‖ ‖b‖]
  obtain ⟨R₀, hR₀, hball_AB⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  let ρ : ℝ := R₀ / 2; have hρ : 0 < ρ := half_pos hR₀
  have hcb_AB : closedBall (0 : H) ρ ⊆ A - B :=
    (closedBall_subset_ball (half_lt_self hR₀)).trans hball_AB
  let X := closedBall (0 : H) ρ
  let _ : CompleteSpace X := isClosed_closedBall.completeSpace_coe
  let _ : Nonempty X := ⟨⟨0, mem_closedBall_self hρ.le⟩⟩
  let F : ℕ → Set X := fun n ↦ ((↑) : X → H) ⁻¹' (M n)
  have hFcov : (⋃ n, F n) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hMcov_AB (hcb_AB x.2)); exact ⟨n, hn⟩
  obtain ⟨n₀, x₀, hx₀⟩ := exists_interior_nonempty_of_iUnion_isClosed_eq_univ
    (fun n ↦ (hMcl n).preimage continuous_subtype_val) hFcov
  obtain ⟨r₁, hr₁, hx₀_ball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx₀)
  let t₀ : ℝ := min (1 / 2) (r₁ / (4 * (ρ + 1)))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (by positivity)
  have ht₀_half : t₀ ≤ 1 / 2 := min_le_left _ _
  have ht₀_r₁ : t₀ * ρ < r₁ / 2 := by
    have hmul := mul_le_mul_of_nonneg_right (min_le_right _ _ : t₀ ≤ _) hρ.le
    refine hmul.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  let y₀ : H := (1 - t₀) • (x₀ : H)
  have hx₀_norm : ‖(x₀ : H)‖ ≤ ρ := by have hm := x₀.2; rwa [mem_closedBall, dist_zero_right] at hm
  have hy₀_norm : ‖y₀‖ ≤ (1 - t₀) * ρ := by
    dsimp [y₀]; rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left hx₀_norm (by linarith)
  let r₀ : ℝ := min (t₀ * ρ) (r₁ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (mul_pos ht₀_pos hρ) (half_pos hr₁)
  have hball_Mn₀ : closedBall y₀ r₀ ⊆ M n₀ := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hz_X : z ∈ closedBall (0 : H) ρ := by
      rw [mem_closedBall, dist_zero_right]
      linarith [norm_le_insert' z y₀, min_le_left (t₀ * ρ) (r₁ / 2)]
    have hz_dist : dist (⟨z, hz_X⟩ : X) x₀ < r₁ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have hdiff : y₀ - (x₀ : H) = -(t₀ • (x₀ : H)) := by dsimp [y₀]; rw [sub_smul, one_smul]; abel
      have hyx : ‖y₀ - (x₀ : H)‖ ≤ t₀ * ρ := by
        rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg ht₀_pos.le]
        exact mul_le_mul_of_nonneg_left hx₀_norm ht₀_pos.le
      linarith [norm_sub_le_norm_sub_add_norm_sub z y₀ (x₀ : H), min_le_right (t₀ * ρ) (r₁ / 2)]
    exact hx₀_ball (Metric.mem_ball.2 hz_dist)
  have hneg_y₀ : -y₀ ∈ A - B := hcb_AB (by
    rw [mem_closedBall, dist_zero_right, norm_neg]; linarith [mul_pos ht₀_pos hρ])
  rcases hneg_y₀ with ⟨a_bar, ha_bar, b_bar, hb_bar, hab_bar⟩; dsimp only at hab_bar
  let R_star : ℝ := max ((n₀ : ℝ) + 1) (max ‖a_bar‖ ‖b_bar‖)
  let s₀ : ℝ := r₀ / 2; have hs₀_pos : 0 < s₀ := half_pos hr₀_pos
  have hsym_ball : ∀ u : H, ‖u‖ ≤ s₀ →
      ∃ a ∈ A, ∃ b ∈ B, ‖a‖ ≤ R_star ∧ ‖b‖ ≤ R_star ∧ a - b = u := fun u hu ↦ by
    have hz_mem : y₀ + (2 : ℝ) • u ∈ closedBall y₀ r₀ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; dsimp [s₀] at hu; linarith
    rcases hball_Mn₀ hz_mem with ⟨a₁, ⟨ha₁A, ha₁_r⟩, b₁, ⟨hb₁B, hb₁_r⟩, hab₁⟩
    dsimp only at hab₁; rw [mem_closedBall, dist_zero_right] at ha₁_r hb₁_r
    refine ⟨(1 / 2 : ℝ) • a_bar + (1 / 2 : ℝ) • a₁,
      hAconv ha_bar ha₁A (by norm_num) (by norm_num) (by norm_num),
      (1 / 2 : ℝ) • b_bar + (1 / 2 : ℝ) • b₁,
      hBconv hb_bar hb₁B (by norm_num) (by norm_num) (by norm_num), ?_, ?_, ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 : ‖a_bar‖ ≤ R_star := (le_max_left _ _).trans (le_max_right _ _)
      have h2 : ‖a₁‖ ≤ R_star := ha₁_r.trans (le_max_left _ _); linarith
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 : ‖b_bar‖ ≤ R_star := (le_max_right _ _).trans (le_max_right _ _)
      have h2 : ‖b₁‖ ≤ R_star := hb₁_r.trans (le_max_left _ _); linarith
    · have hcomb : ((1 / 2 : ℝ) • a_bar + (1 / 2 : ℝ) • a₁) -
          ((1 / 2 : ℝ) • b_bar + (1 / 2 : ℝ) • b₁) =
          (1 / 2 : ℝ) • (a_bar - b_bar) + (1 / 2 : ℝ) • (a₁ - b₁) := by
        rw [smul_sub, smul_sub]; abel
      have htwo : (1 / 2 : ℝ) * 2 = 1 := by norm_num
      rw [hcomb, hab_bar, hab₁, smul_neg, smul_add, smul_smul (1 / 2 : ℝ) (2 : ℝ) u, htwo,
        one_smul]
      abel
  have hv0 : displacementVec A B = 0 :=
    displacementVec_eq_zero_of_inter_nonempty hAB hAconv hBconv
  have hE_eq : bestApproxLeft A B = A ∩ B := bestApproxLeft_eq_inter_of_nonempty hAB hBcl
  have hF_eq : bestApproxRight A B = A ∩ B := bestApproxRight_eq_inter_of_nonempty hAB hAcl
  refine isBoundedlyRegularPair_iff.2
    ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hE_eq ▸ hAB, hF_eq ▸ hAB, fun r hr ε hε ↦ ?_⟩
  have hR_nn : 0 ≤ R_star := (by positivity : (0 : ℝ) ≤ (n₀ : ℝ) + 1).trans (le_max_left _ _)
  let C_r : ℝ := 1 + 2 * (r + 1 + R_star) / s₀; have hCr_pos : 0 < C_r := by positivity
  let δ : ℝ := min 1 (ε / C_r); have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hCr_pos)
  refine ⟨δ, hδ_pos, fun x hxr hxd ↦ ?_⟩
  simp only [hv0, Set.sub_singleton, sub_zero, Set.image_id'] at hxd; rw [hE_eq]
  let d : ℝ := max (infDist x A) (infDist x B)
  rcases eq_or_lt_of_le (le_trans infDist_nonneg (le_max_left _ _) : 0 ≤ d) with hd0 | hd_pos
  · have hxA : x ∈ A := (hAcl.mem_iff_infDist_zero hAne).2
      (le_antisymm ((le_max_left _ _).trans hd0.symm.le) infDist_nonneg)
    have hxB : x ∈ B := (hBcl.mem_iff_infDist_zero hBne).2
      (le_antisymm ((le_max_right _ _).trans hd0.symm.le) infDist_nonneg)
    have hxAB : x ∈ A ∩ B := ⟨hxA, hxB⟩
    rw [infDist_zero_of_mem hxAB]; exact hε.le
  · let a := metricProj A x; let b := metricProj B x
    have haA : a ∈ A := metricProj_mem hAne hAcl hAconv x
    have hbB : b ∈ B := metricProj_mem hBne hBcl hBconv x
    have hxa : ‖x - a‖ ≤ d :=
      (norm_sub_metricProj_eq_infDist hAne hAcl hAconv x).trans_le (le_max_left _ _)
    have hxb : ‖x - b‖ ≤ d :=
      (norm_sub_metricProj_eq_infDist hBne hBcl hBconv x).trans_le (le_max_right _ _)
    have hd_le1 : d ≤ 1 := hxd.trans (min_le_left _ _)
    have hx_norm : ‖x‖ ≤ r := by rwa [mem_closedBall, dist_zero_right] at hxr
    have ha_norm : ‖a‖ ≤ r + 1 := by
      linarith [show ‖a‖ ≤ ‖x‖ + ‖x - a‖ by simpa [norm_sub_rev] using norm_le_insert' a x]
    have hba_norm : ‖b - a‖ ≤ 2 * d := by
      have hdiff : b - a = (x - a) - (x - b) := by abel
      rw [hdiff]; exact (norm_sub_le _ _).trans (by linarith)
    let u : H := (s₀ / (2 * d)) • (b - a)
    have hu_le : ‖u‖ ≤ s₀ := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hba_norm (by positivity)).trans_eq
        (div_mul_cancel₀ s₀ (by positivity))
    obtain ⟨a_u, ha_uA, b_u, hb_uB, ha_u_r, _, hab_u⟩ := hsym_ball u hu_le
    let lam : ℝ := (2 * d) / (s₀ + 2 * d)
    have hlam_pos : 0 < lam := by dsimp [lam]; positivity
    have hlam_lt1 : lam < 1 := by dsimp [lam]; rw [div_lt_one (by positivity)]; linarith
    let c : H := (1 - lam) • a + lam • a_u
    have hcA : c ∈ A := hAconv haA ha_uA (sub_nonneg.2 hlam_lt1.le) hlam_pos.le (sub_add_cancel 1 _)
    have hc_eq_B : c = (1 - lam) • b + lam • b_u := by
      apply sub_eq_zero.1
      have hdiff : ((1 - lam) • a + lam • a_u) - ((1 - lam) • b + lam • b_u) =
          lam • (a_u - b_u) - (1 - lam) • (b - a) := by rw [smul_sub, smul_sub]; abel
      rw [hdiff, hab_u]; dsimp [u]; rw [smul_smul, ← sub_smul]
      have hcoef : lam * (s₀ / (2 * d)) - (1 - lam) = 0 := by
        dsimp [lam]; field_simp [(by positivity : s₀ + 2 * d ≠ 0), hd_pos.ne']; ring
      rw [hcoef, zero_smul]
    have hcB : c ∈ B :=
      hc_eq_B ▸ hBconv hbB hb_uB (sub_nonneg.2 hlam_lt1.le) hlam_pos.le (sub_add_cancel 1 _)
    have hxc_le : ‖x - c‖ ≤ C_r * d := by
      have hxc : x - c = (x - a) + lam • (a - a_u) := by
        dsimp [c]; rw [sub_smul, one_smul, smul_sub]; abel
      have hlam_ub : lam ≤ (2 * d) / s₀ := div_le_div_of_nonneg_left (by positivity) hs₀_pos
        (by linarith)
      have ha_au : ‖a - a_u‖ ≤ r + 1 + R_star := (norm_sub_le a a_u).trans (by linarith)
      calc ‖x - c‖ ≤ ‖x - a‖ + ‖lam • (a - a_u)‖ := hxc ▸ norm_add_le _ _
        _ = ‖x - a‖ + lam * ‖a - a_u‖ := by rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
        _ ≤ d + ((2 * d) / s₀) * (r + 1 + R_star) :=
            add_le_add hxa (mul_le_mul hlam_ub ha_au (norm_nonneg _) (by positivity))
        _ = C_r * d := by dsimp [C_r]; ring
    have hd_Cr : C_r * d ≤ ε :=
      (mul_le_mul_of_nonneg_left (hxd.trans (min_le_right _ _)) hCr_pos.le).trans_eq
        (mul_div_cancel₀ ε hCr_pos.ne')
    have hcAB : c ∈ A ∩ B := ⟨hcA, hcB⟩
    exact (infDist_le_dist_of_mem hcAB).trans ((dist_eq_norm x c).trans_le (hxc_le.trans hd_Cr))

/-- Bauschke–Borwein / Robinson–Ursescu regular intersection theorem: if `A, B` are closed convex
sets in a real Hilbert space `H` with `(A ∩ B).Nonempty` and `0 ∈ interior (A - B)`, then `(A, B)`
is boundedly regular (`IsBoundedlyRegularPair A B`). -/
theorem isBoundedlyRegularPair_of_zero_mem_interior_sub {A B : Set H}
    (hAcl : IsClosed A) (hAconv : Convex ℝ A) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (hAB : (A ∩ B).Nonempty) (hint : (0 : H) ∈ interior (A - B)) :
    IsBoundedlyRegularPair A B := by
  obtain ⟨c₀, hc₀A, hc₀B⟩ := hAB; rw [← isBoundedlyRegularPair_add_singleton_iff (-c₀)]
  exact isBoundedlyRegularPair_of_zero_mem_inter_and_interior_sub
    (hAcl.add_right_of_isCompact isCompact_singleton) (hAconv.add (convex_singleton (-c₀)))
    (hBcl.add_right_of_isCompact isCompact_singleton) (hBconv.add (convex_singleton (-c₀)))
    ⟨c₀, hc₀A, -c₀, rfl, add_neg_cancel c₀⟩ ⟨c₀, hc₀B, -c₀, rfl, add_neg_cancel c₀⟩
    (by rwa [add_singleton_sub_add_singleton])

end RobinsonUrsescuBoundedRegularity

/-! ### 5. Intersecting Case ($A \cap B \neq \emptyset$), Main Theorem, and Bounded Corollary -/

section IntersectingHelpers
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ H] in
private theorem hausdorffEDist_add_singleton_le (B : Set H) (z : H) :
    hausdorffEDist B (B + {z}) ≤ ENNReal.ofReal ‖z‖ := by
  rw [hausdorffEDist_def, max_le_iff]; constructor <;> refine iSup₂_le fun y hy ↦ ?_
  · have hyz : y + z ∈ B + {z} := ⟨y, hy, z, rfl, rfl⟩
    refine (infEDist_le_edist_of_mem hyz).trans ?_
    rw [edist_dist, dist_eq_norm, sub_add_cancel_left, norm_neg]
  · rcases hy with ⟨b, hb, _, rfl, rfl⟩
    refine (infEDist_le_edist_of_mem hb).trans ?_
    rw [edist_dist, dist_eq_norm, add_sub_cancel_left]

private theorem exists_level_pt_on_segment (f : StrongDual ℝ H) {β δ₁ δ₂ : ℝ} {x y w : H}
    (hfy : f y ≤ β) (hfx : β ≤ f x) (hxw : ‖x - w‖ ≤ δ₁) (hyw : ‖y - w‖ ≤ δ₂) :
    ∃ s : H, f s = β ∧ ‖s - w‖ ≤ max δ₁ δ₂ ∧ ‖x - s‖ ≤ δ₁ + δ₂ ∧ ‖y - s‖ ≤ δ₁ + δ₂ := by
  have hxy : ‖x - y‖ ≤ δ₁ + δ₂ := by
    have hdiff : x - y = (x - w) - (y - w) := by abel
    rw [hdiff]; exact (norm_sub_le _ _).trans (add_le_add hxw hyw)
  rcases eq_or_lt_of_le (sub_nonneg.2 (hfy.trans hfx)) with hdf0 | hdf_pos
  · refine ⟨x, le_antisymm (by linarith) hfx, hxw.trans (le_max_left _ _), ?_,
      by rwa [norm_sub_rev]⟩
    rw [sub_self, norm_zero]; linarith [norm_nonneg (x - w), norm_nonneg (y - w)]
  · let t : ℝ := (f x - β) / (f x - f y)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hfx) hdf_pos.le
    have ht1 : t ≤ 1 := (div_le_one hdf_pos).2 (by linarith)
    let s : H := (1 - t) • x + t • y
    refine ⟨s, ?_, ?_, ?_, ?_⟩
    · dsimp [s, t]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      field_simp [hdf_pos.ne']; ring
    · have hsw : s - w = (1 - t) • (x - w) + t • (y - w) := by
        dsimp [s]; rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
      rw [hsw]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1), Real.norm_of_nonneg ht0]
      linarith [mul_le_mul_of_nonneg_left (hxw.trans (le_max_left δ₁ δ₂)) (sub_nonneg.2 ht1),
        mul_le_mul_of_nonneg_left (hyw.trans (le_max_right δ₁ δ₂)) ht0]
    · have hxs : x - s = t • (x - y) := by dsimp [s]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hxs, norm_smul, Real.norm_of_nonneg ht0]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans hxy
    · have hys : y - s = (1 - t) • (y - x) := by
        dsimp [s]; rw [sub_smul, sub_smul, one_smul, one_smul, smul_sub]; abel
      rw [hys, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1), norm_sub_rev]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hxy

end IntersectingHelpers

section IntersectingAndMainTheorem
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem exists_sep_functional_of_zero_notMem_interior_sub {A₁ B₁ : Set H}
    (hA₁cl : IsClosed A₁) (hA₁conv : Convex ℝ A₁) (hA₁bd : IsBounded A₁)
    (hB₁cl : IsClosed B₁) (hB₁conv : Convex ℝ B₁)
    (h0A₁ : (0 : H) ∈ A₁) (h0B₁ : (0 : H) ∈ B₁)
    (hnotint : (0 : H) ∉ interior (A₁ - B₁)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (u₁ : H) (f₁ : StrongDual ℝ H) (β₁ : ℝ),
      ‖u₁‖ = 1 ∧ ‖f₁‖ = 1 ∧
      (∀ b' ∈ B₁ + {δ • u₁}, f₁ b' ≤ β₁) ∧ (∀ a ∈ A₁, β₁ ≤ f₁ a) := by
  let C₁ : Set H := A₁ - B₁
  have hC₁_cl : IsClosed C₁ :=
    isClosed_sub_of_isClosed_convex_isBounded hA₁cl hA₁conv hA₁bd hB₁cl hB₁conv
  have hC₁_conv : Convex ℝ C₁ := hA₁conv.sub hB₁conv
  have h0_C₁ : (0 : H) ∈ C₁ := ⟨0, h0A₁, 0, h0B₁, sub_self 0⟩
  have h0_not_alg : (0 : H) ∉ algInterior C₁ := fun h0_alg ↦ by
    have habs : IsAbsorbingSet C₁ := by
      simpa [Set.sub_singleton] using mem_algInterior_iff_isAbsorbingSet_sub.1 h0_alg
    let F : ℕ → Set H := fun n ↦ ((n : ℝ) + 1) • C₁
    have hFcl : ∀ n, IsClosed (F n) := fun n ↦ by
      have hc_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hpre : (fun x : H ↦ ((n : ℝ) + 1)⁻¹ • x) ⁻¹' C₁ = F n := by
        ext x; constructor
        · intro hx; exact ⟨_, hx, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]⟩
        · rintro ⟨z, hz, rfl⟩; change ((n : ℝ) + 1)⁻¹ • (((n : ℝ) + 1) • z) ∈ C₁
          rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      exact hpre ▸ hC₁_cl.preimage (continuous_id.const_smul _)
    have hFcov : (⋃ n, F n) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨α, _, hα⟩ := habs x; obtain ⟨n, hn⟩ := exists_nat_gt α
      exact ⟨n, hα ((n : ℝ) + 1) (by linarith)⟩
    obtain ⟨n₀, y₀, hy₀⟩ := exists_interior_nonempty_of_iUnion_isClosed_eq_univ hFcl hFcov
    have hint_ne : (interior C₁).Nonempty := by
      let c₀ : ℝ := (n₀ : ℝ) + 1; have hc₀_ne : c₀ ≠ 0 := by dsimp [c₀]; positivity
      let U : Set H := (fun z : H ↦ c₀ • z) ⁻¹' interior (F n₀)
      have hU_sub : U ⊆ C₁ := fun z hz ↦ by
        rcases interior_subset hz with ⟨w, hw, hwz⟩; exact (smul_right_inj hc₀_ne).1 hwz ▸ hw
      refine ⟨c₀⁻¹ • y₀, interior_maximal hU_sub
        (isOpen_interior.preimage (continuous_id.const_smul c₀)) ?_⟩
      change c₀ • (c₀⁻¹ • y₀) ∈ interior (F n₀); rwa [smul_smul, mul_inv_cancel₀ hc₀_ne, one_smul]
    rw [algInterior_eq_interior_of_convex_of_interior_nonempty hC₁_conv hint_ne] at h0_alg
    exact hnotint h0_alg
  rw [mem_algInterior_iff_Ico] at h0_not_alg; push Not at h0_not_alg
  obtain ⟨u₁, hu₁_norm, hu₁_fail⟩ := h0_not_alg h0_C₁
  have hδu_notMem : δ • u₁ ∉ C₁ := fun hmem ↦ by
    obtain ⟨t, ⟨ht0, htδ⟩, ht_not⟩ := hu₁_fail δ hδ
    have hcomb : t • u₁ = (1 - t / δ) • (0 : H) + (t / δ) • (δ • u₁) := by
      rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ hδ.ne']
    exact ht_not (by
      rw [zero_add, hcomb]
      exact hC₁_conv h0_C₁ hmem (sub_nonneg.2 ((div_le_one hδ).2 htδ.le))
        (div_nonneg ht0 hδ.le) (sub_add_cancel 1 _))
  let C_sep : Set H := C₁ + {-(δ • u₁)}
  have hCsep_ne : C_sep.Nonempty := ⟨0 + -(δ • u₁), Set.add_mem_add h0_C₁ (Set.mem_singleton _)⟩
  have hCsep_cl : IsClosed C_sep := hC₁_cl.add_right_of_isCompact isCompact_singleton
  have hCsep_conv : Convex ℝ C_sep := hC₁_conv.add (convex_singleton _)
  have h0_not_Csep : (0 : H) ∉ C_sep := by
    rintro ⟨c, hc, _, rfl, hc0⟩; dsimp only at hc0
    have hc_eq : c = δ • u₁ := eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
    exact hδu_notMem (hc_eq ▸ hc)
  let z₀ : H := metricProj C_sep 0
  have hz₀_mem : z₀ ∈ C_sep := metricProj_mem hCsep_ne hCsep_cl hCsep_conv 0
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.2 fun h0 ↦ h0_not_Csep (h0 ▸ hz₀_mem)
  let f₁ : StrongDual ℝ H := InnerProductSpace.toDual ℝ H (‖z₀‖⁻¹ • z₀)
  have hf₁_norm : ‖f₁‖ = 1 := by
    dsimp [f₁]; rw [LinearIsometryEquiv.norm_map, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hz₀_pos.le), inv_mul_cancel₀ hz₀_pos.ne']
  have hsep_all : ∀ b' ∈ B₁ + {δ • u₁}, ∀ a ∈ A₁, f₁ b' ≤ f₁ a := by
    rintro _ ⟨b, hb, _, rfl, rfl⟩ a ha; dsimp only
    have hvar := ((eq_metricProj_iff_inner_le_zero hCsep_ne hCsep_cl hCsep_conv).1
      (rfl : z₀ = _)).2 _ (Set.add_mem_add (Set.sub_mem_sub ha hb) (Set.mem_singleton _))
    have hsub : (a - b) + -(δ • u₁) - z₀ = a - (b + δ • u₁) - z₀ := by abel
    rw [zero_sub, hsub, inner_neg_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq] at hvar
    change ⟪‖z₀‖⁻¹ • z₀, b + δ • u₁⟫ ≤ ⟪‖z₀‖⁻¹ • z₀, a⟫
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖z₀‖]) (inv_nonneg.2 hz₀_pos.le)
  have hA₁_bddBelow : BddBelow (f₁ '' A₁) :=
    ⟨f₁ (0 + δ • u₁), by rintro _ ⟨a, ha, rfl⟩; exact hsep_all _ ⟨0, h0B₁, _, rfl, rfl⟩ a ha⟩
  refine ⟨u₁, f₁, sInf (f₁ '' A₁), hu₁_norm, hf₁_norm, fun b' hb' ↦
    le_csInf ⟨f₁ 0, 0, h0A₁, rfl⟩ (by rintro _ ⟨a, ha, rfl⟩; exact hsep_all b' hb' a ha),
    fun a ha ↦ csInf_le hA₁_bddBelow ⟨a, ha, rfl⟩⟩

private theorem not_isDStablePair_of_not_isRegularPair_of_zero_mem_and_notMem_interior {A B : Set H}
    (hAcl : IsClosed A) (hAconv : Convex ℝ A) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (h0A : (0 : H) ∈ A) (h0B : (0 : H) ∈ B)
    (hnotreg : ¬ IsRegularPair A B) (hnotint : (0 : H) ∉ interior (A - B)) :
    ¬ IsDStablePair A B := by
  intro hstab
  have hAne : A.Nonempty := ⟨0, h0A⟩; have hBne : B.Nonempty := ⟨0, h0B⟩
  have hAB : (A ∩ B).Nonempty := ⟨0, h0A, h0B⟩
  have hABcl : IsClosed (A ∩ B) := hAcl.inter hBcl
  have hABconv : Convex ℝ (A ∩ B) := hAconv.inter hBconv
  have hv0 : displacementVec A B = 0 :=
    displacementVec_eq_zero_of_inter_nonempty hAB hAconv hBconv
  have hE_eq : bestApproxLeft A B = A ∩ B := bestApproxLeft_eq_inter_of_nonempty hAB hBcl
  have hF_eq : bestApproxRight A B = A ∩ B := bestApproxRight_eq_inter_of_nonempty hAB hAcl
  have hnotmod : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ δ : ℝ, 0 < δ → ∃ w : H,
      max (infDist w A) (infDist w B) ≤ δ ∧ ε₁ < infDist w (A ∩ B) := by
    rw [isRegularPair_iff] at hnotreg; push Not at hnotreg
    obtain ⟨ε₁, hε₁, hfail⟩ := hnotreg hAne hAcl hAconv hBne hBcl hBconv (hE_eq ▸ hAB) (hF_eq ▸ hAB)
    refine ⟨ε₁, hε₁, fun δ hδ ↦ ?_⟩; obtain ⟨w, hw1, hw2⟩ := hfail δ hδ
    simp only [hv0, Set.sub_singleton, sub_zero, Set.image_id', hE_eq] at hw1 hw2
    exact ⟨w, hw1, hw2⟩
  obtain ⟨ε₁, hε₁, hfail⟩ := hnotmod
  let ε₀ : ℝ := min (ε₁ / 3) (1 / 2)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by norm_num)
  have hex_w : ∀ h : ℕ, ∃ w : H,
      max (infDist w A) (infDist w B) ≤ min (ε₀ / 7) (1 / ((h : ℝ) + 1)) ∧
      3 * ε₀ < infDist w (A ∩ B) := fun h ↦ by
    obtain ⟨w, hw1, hw2⟩ := hfail (min (ε₀ / 7) (1 / ((h : ℝ) + 1)))
      (lt_min (by positivity) (by positivity))
    exact ⟨w, hw1, (by linarith [min_le_left (ε₁ / 3) (1 / 2)] : 3 * ε₀ ≤ ε₁).trans_lt hw2⟩
  choose w_seq hw_ub hw_far using hex_w
  let δ_seq : ℕ → ℝ := fun h ↦ max (infDist (w_seq h) A) (infDist (w_seq h) B)
  have hδ_pos : ∀ h, 0 < δ_seq h := fun h ↦ by
    by_contra hle; push Not at hle
    have hwAB : w_seq h ∈ A ∩ B :=
      ⟨(hAcl.mem_iff_infDist_zero hAne).2
          (le_antisymm ((le_max_left _ _).trans hle) infDist_nonneg),
        (hBcl.mem_iff_infDist_zero hBne).2
          (le_antisymm ((le_max_right _ _).trans hle) infDist_nonneg)⟩
    linarith [hw_far h, infDist_zero_of_mem hwAB]
  have hδ_lt_ε₀ : ∀ h, δ_seq h ≤ ε₀ / 7 := fun h ↦ (hw_ub h).trans (min_le_left _ _)
  have hη_lim : Tendsto (fun h ↦ 10 * δ_seq h) atTop (nhds 0) := by
    have hinv : Tendsto (fun h : ℕ ↦ 10 / ((h : ℝ) + 1)) atTop (nhds 0) := by
      simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using
        (tendsto_const_nhds (x := (10 : ℝ))).mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun h ↦ mul_nonneg (by norm_num) (hδ_pos h).le) fun h ↦ ?_
    have h2 := mul_le_mul_of_nonneg_left ((hw_ub h).trans (min_le_right _ _))
      (by norm_num : (0 : ℝ) ≤ 10)
    linarith [show 10 * (1 / ((h : ℝ) + 1)) = 10 / ((h : ℝ) + 1) by ring]
  have hstab_inf := (isDStablePair_iff_infDist.1 hstab).2.2.2.2.2.2.2.2
  have hunpert_lim : ∀ q : H,
      Tendsto (fun k ↦ infDist (altProjIter A B (k + 1) q) (A ∩ B)) atTop (nhds 0) := fun q ↦ by
    simpa only [pertAltProjSeqA_const, altProjSeqA_def, hE_eq] using
      (hstab_inf (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ ⟨hAne, hAcl, hAconv⟩)
        (fun _ ↦ ⟨hBne, hBcl, hBconv⟩) (attouchWetsTendsto_const_set A)
        (attouchWetsTendsto_const_set B) q).1
  refine not_tendsto_infDist_of_forall_steering_step hAne hAcl hAconv hBne hBcl hBconv
    hε₀ hη_lim (fun h q_prev ↦ ?_) (fun A_s B_s hAs hBs hAaw hBaw a₀ ↦
      (hstab_inf A_s B_s hAs hBs hAaw hBaw a₀).1)
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 (hunpert_lim q_prev)) ε₀ hε₀
  let n_h : ℕ := k + 1; let pTilde : H := altProjIter A B n_h q_prev
  have hpTilde_dist : infDist pTilde (A ∩ B) ≤ ε₀ := by
    have hlt := hk k le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at hlt
    exact hlt.le
  let p_h : H := metricProj (A ∩ B) pTilde
  have hp_AB : p_h ∈ A ∩ B := metricProj_mem hAB hABcl hABconv pTilde
  have hp_dist : ‖pTilde - p_h‖ ≤ ε₀ :=
    (norm_sub_metricProj_eq_infDist hAB hABcl hABconv pTilde).trans_le hpTilde_dist
  let aTilde_h : H := metricProj A (w_seq h); let bTilde_h : H := metricProj B (w_seq h)
  have haTilde_A : aTilde_h ∈ A := metricProj_mem hAne hAcl hAconv (w_seq h)
  have hbTilde_B : bTilde_h ∈ B := metricProj_mem hBne hBcl hBconv (w_seq h)
  have haTilde_dist : ‖aTilde_h - w_seq h‖ ≤ δ_seq h := by
    rw [norm_sub_rev, norm_sub_metricProj_eq_infDist hAne hAcl hAconv (w_seq h)]
    exact le_max_left _ _
  have hbTilde_dist : ‖bTilde_h - w_seq h‖ ≤ δ_seq h := by
    rw [norm_sub_rev, norm_sub_metricProj_eq_infDist hBne hBcl hBconv (w_seq h)]
    exact le_max_right _ _
  let r_h : ℝ := max (max ‖p_h‖ ‖aTilde_h‖) ((h : ℝ) + 1)
  have hr_ge_h : ((h : ℝ) + 1) ≤ r_h := le_max_right _ _
  have hr_ge_one : 1 ≤ r_h :=
    (by linarith [Nat.cast_nonneg (α := ℝ) h] : (1 : ℝ) ≤ (h : ℝ) + 1).trans hr_ge_h
  let A₁ : Set H := A ∩ closedBall 0 r_h
  have h0_A₁ : (0 : H) ∈ A₁ := ⟨h0A, mem_closedBall_self (by positivity)⟩
  have hp_A₁ : p_h ∈ A₁ := ⟨hp_AB.1, mem_closedBall.2 (by
    rw [dist_zero_right]; exact (le_max_left ‖p_h‖ ‖aTilde_h‖).trans (le_max_left _ _))⟩
  have haTilde_A₁ : aTilde_h ∈ A₁ := ⟨haTilde_A, mem_closedBall.2 (by
    rw [dist_zero_right]; exact (le_max_right ‖p_h‖ ‖aTilde_h‖).trans (le_max_left _ _))⟩
  have hnotint₁ : (0 : H) ∉ interior (A₁ - B) := fun h0 ↦
    hnotint (interior_mono (Set.sub_subset_sub inter_subset_left Subset.rfl) h0)
  obtain ⟨u₁, f₁, β₁, hu₁_norm, hf₁_norm, hf₁_B, hf₁_A⟩ :=
    exists_sep_functional_of_zero_notMem_interior_sub
      (hAcl.inter isClosed_closedBall) (hAconv.inter (convex_closedBall 0 r_h))
      (isBounded_closedBall.subset inter_subset_right) hBcl hBconv h0_A₁ h0B hnotint₁ (hδ_pos h)
  let B₁' : Set H := B + {(δ_seq h) • u₁}
  have hp_B₁' : p_h + (δ_seq h) • u₁ ∈ B₁' := Set.add_mem_add hp_AB.2 (Set.mem_singleton _)
  have hbTilde_B₁' : bTilde_h + (δ_seq h) • u₁ ∈ B₁' :=
    Set.add_mem_add hbTilde_B (Set.mem_singleton _)
  have hdu₁_norm : ‖(δ_seq h) • u₁‖ = δ_seq h := by
    rw [norm_smul, Real.norm_of_nonneg (hδ_pos h).le, hu₁_norm, mul_one]
  obtain ⟨s₁, hfs₁, hs₁_p, hp_s₁, hpB_s₁⟩ := exists_level_pt_on_segment f₁
    (hf₁_B _ hp_B₁') (hf₁_A p_h hp_A₁)
    (by rw [sub_self, norm_zero] : ‖p_h - p_h‖ ≤ 0)
    (by rw [add_sub_cancel_left, hdu₁_norm] : ‖p_h + (δ_seq h) • u₁ - p_h‖ ≤ δ_seq h)
  obtain ⟨t₁, hft₁, ht₁_w, ha_t₁, hb_t₁⟩ := exists_level_pt_on_segment f₁
    (hf₁_B _ hbTilde_B₁') (hf₁_A aTilde_h haTilde_A₁) haTilde_dist
    (by
      have hdiff : bTilde_h + (δ_seq h) • u₁ - w_seq h = (bTilde_h - w_seq h) + (δ_seq h) • u₁ := by
        abel
      rw [hdiff]; exact (norm_add_le _ _).trans (by linarith [hbTilde_dist, hdu₁_norm]) :
        ‖bTilde_h + (δ_seq h) • u₁ - w_seq h‖ ≤ 2 * δ_seq h)
  have hs₁_p' : ‖s₁ - p_h‖ ≤ δ_seq h := hs₁_p.trans (max_eq_right (hδ_pos h).le).le
  have ht₁_w' : ‖t₁ - w_seq h‖ ≤ 2 * δ_seq h :=
    ht₁_w.trans (max_eq_right (by linarith [hδ_pos h])).le
  have hst_ne : s₁ ≠ t₁ := fun heq ↦ by
    have hs_inf : infDist s₁ (A ∩ B) ≤ δ_seq h :=
      (infDist_le_dist_of_mem hp_AB).trans ((dist_eq_norm s₁ p_h).trans_le hs₁_p')
    have ht_inf := infDist_le_infDist_add_dist (x := w_seq h) (y := t₁) (s := A ∩ B)
    rw [dist_comm, dist_eq_norm] at ht_inf; rw [heq] at hs_inf
    linarith [hw_far h, hδ_lt_ε₀ h]
  obtain ⟨m_h, AHat_h, BHat_h, hAH_ne, hAH_cl, hAH_cv, hBH_ne, hBH_cl, hBH_cv,
      hAH_hd, hBH_hd, _, hm_end⟩ :=
    exists_perturbed_sets_steering_iterations ⟨p_h, hp_A₁⟩
      (hAcl.inter isClosed_closedBall) (hAconv.inter (convex_closedBall 0 r_h))
      (hBne.add (Set.singleton_nonempty _)) (hBcl.add_right_of_isCompact isCompact_singleton)
      (hBconv.add (convex_singleton _)) hf₁_norm (le_refl (0 : ℝ)) hr_ge_one
      (by linarith [hδ_pos h] : 0 < 3 * δ_seq h)
      (fun b' hb' ↦ by rw [sub_zero]; exact hf₁_B b' hb') hf₁_A inter_subset_right
      hfs₁ hft₁ hst_ne
      ⟨p_h, mem_closedBall.2 (by rw [dist_eq_norm]; linarith [hδ_pos h]), hp_A₁⟩
      ⟨aTilde_h, mem_closedBall.2 (by rw [dist_eq_norm]; linarith), haTilde_A₁⟩
      (by rw [zero_smul, sub_zero]; exact ⟨p_h + (δ_seq h) • u₁,
        mem_closedBall.2 (by rw [dist_eq_norm]; linarith [hδ_pos h]), hp_B₁'⟩)
      (by rw [zero_smul, sub_zero]; exact ⟨bTilde_h + (δ_seq h) • u₁,
        mem_closedBall.2 (by rw [dist_eq_norm]; linarith), hbTilde_B₁'⟩)
  have hAH_hd10 : hausdorffEDist A₁ AHat_h ≤ ENNReal.ofReal (10 * δ_seq h) :=
    hAH_hd.trans (ENNReal.ofReal_le_ofReal (by linarith [hδ_pos h]))
  have hBH_hd10 : hausdorffEDist B BHat_h ≤ ENNReal.ofReal (10 * δ_seq h) := by
    refine (hausdorffEDist_triangle (s := B) (t := B₁') (u := BHat_h)).trans ?_
    have hBB₁ : hausdorffEDist B B₁' ≤ ENNReal.ofReal (δ_seq h) := by
      simpa only [hdu₁_norm] using hausdorffEDist_add_singleton_le B ((δ_seq h) • u₁)
    have hsum : ENNReal.ofReal (δ_seq h) + ENNReal.ofReal (3 * (3 * δ_seq h)) =
        ENNReal.ofReal (10 * δ_seq h) := by
      rw [← ENNReal.ofReal_add (hδ_pos h).le (by linarith [hδ_pos h])]; congr 1; ring
    exact hsum ▸ add_le_add hBB₁ hBH_hd
  refine ⟨n_h, m_h, r_h, AHat_h, BHat_h, Nat.le_add_left 1 k, hr_ge_h,
    hAH_ne, hAH_cl, hAH_cv, hBH_ne, hBH_cl, hBH_cv, hAH_hd10, hBH_hd10, ?_⟩
  rw [hE_eq]
  let q_next := altProjIter AHat_h BHat_h m_h pTilde
  let s_next := altProjIter AHat_h BHat_h m_h s₁
  have hs_t₁ : ‖s_next - t₁‖ ≤ 3 * δ_seq h := by
    have hm := hm_end.1; rwa [mem_closedBall, dist_eq_norm] at hm
  have hq_s : ‖q_next - s_next‖ ≤ ε₀ + δ_seq h := by
    have hp_s₁' : ‖p_h - s₁‖ ≤ δ_seq h := by rwa [norm_sub_rev] at hs₁_p'
    exact (norm_altProjIter_sub_le hAH_ne hAH_cl hAH_cv hBH_ne hBH_cl hBH_cv m_h pTilde s₁).trans
      ((norm_sub_le_norm_sub_add_norm_sub pTilde p_h s₁).trans (by linarith))
  have hq_w : ‖q_next - w_seq h‖ ≤ ε₀ + 6 * δ_seq h := by
    linarith [norm_sub_le_norm_sub_add_norm_sub q_next s_next (w_seq h),
      norm_sub_le_norm_sub_add_norm_sub s_next t₁ (w_seq h)]
  have htri := infDist_le_infDist_add_dist (x := w_seq h) (y := q_next) (s := A ∩ B)
  rw [dist_comm, dist_eq_norm] at htri; linarith [hw_far h, hδ_lt_ε₀ h]

/-- Converse regularity theorem in the intersecting case under `0 ∉ interior (A - B)`: if `A, B`
are closed convex subsets of `H` with `(A ∩ B).Nonempty`, `(A, B)` is not regular, and
`0 ∉ interior (A - B)`, then `(A, B)` is not $d$-stable. -/
theorem not_isDStablePair_of_not_isRegularPair_of_zero_notMem_interior_sub {A B : Set H}
    (hAcl : IsClosed A) (hAconv : Convex ℝ A) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (hAB : (A ∩ B).Nonempty) (hnotreg : ¬ IsRegularPair A B)
    (hnotint : (0 : H) ∉ interior (A - B)) : ¬ IsDStablePair A B := by
  obtain ⟨c₀, hc₀A, hc₀B⟩ := hAB; rw [← isDStablePair_add_singleton_iff (-c₀)]
  exact not_isDStablePair_of_not_isRegularPair_of_zero_mem_and_notMem_interior
    (hAcl.add_right_of_isCompact isCompact_singleton) (hAconv.add (convex_singleton (-c₀)))
    (hBcl.add_right_of_isCompact isCompact_singleton) (hBconv.add (convex_singleton (-c₀)))
    ⟨c₀, hc₀A, -c₀, rfl, add_neg_cancel c₀⟩ ⟨c₀, hc₀B, -c₀, rfl, add_neg_cancel c₀⟩
    (by rwa [isRegularPair_add_singleton_iff]) (by rwa [add_singleton_sub_add_singleton])

/-- Unconditional converse bounded-regularity theorem in the intersecting case: if `A, B` are
closed convex subsets of `H` with `(A ∩ B).Nonempty` and `(A, B)` is not boundedly regular, then
`(A, B)` is not $d$-stable. -/
theorem not_isDStablePair_of_not_isBoundedlyRegularPair_of_inter_nonempty {A B : Set H}
    (hAcl : IsClosed A) (hAconv : Convex ℝ A) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (hAB : (A ∩ B).Nonempty) (hnotbreg : ¬ IsBoundedlyRegularPair A B) : ¬ IsDStablePair A B :=
  not_isDStablePair_of_not_isRegularPair_of_zero_notMem_interior_sub hAcl hAconv hBcl hBconv hAB
    (fun hreg ↦ hnotbreg hreg.isBoundedlyRegularPair)
    (fun hint ↦ hnotbreg
      (isBoundedlyRegularPair_of_zero_mem_interior_sub hAcl hAconv hBcl hBconv hAB hint))

/-- Converse regularity theorem when `A ∩ B` is nonempty and bounded: if `A, B` are closed convex
subsets of `H` with `(A ∩ B).Nonempty` and `IsBounded (A ∩ B)`, and `(A, B)` is not regular, then
`(A, B)` is not $d$-stable. -/
theorem not_isDStablePair_of_not_isRegularPair_of_isBounded_inter {A B : Set H}
    (hAcl : IsClosed A) (hAconv : Convex ℝ A) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (hAB : (A ∩ B).Nonempty) (hAB_bdd : Bornology.IsBounded (A ∩ B))
    (hnotreg : ¬ IsRegularPair A B) : ¬ IsDStablePair A B := by
  have hE_bdd : Bornology.IsBounded (bestApproxLeft A B) := by
    rwa [bestApproxLeft_eq_inter_of_nonempty hAB hBcl]
  exact not_isDStablePair_of_not_isBoundedlyRegularPair_of_inter_nonempty hAcl hAconv hBcl hBconv
    hAB (fun hbreg ↦ hnotreg ((isRegularPair_iff_isBoundedlyRegularPair_of_isBounded hE_bdd).2
      hbreg))

/-- Every $d$-stable pair `(A, B)` of nonempty closed convex subsets of a real Hilbert space `H` is
boundedly regular (`IsBoundedlyRegularPair A B`). -/
theorem isBoundedlyRegularPair_of_isDStablePair {A B : Set H} (hstab : IsDStablePair A B) :
    IsBoundedlyRegularPair A B := by
  obtain ⟨_, hAcl, hAconv, _, hBcl, hBconv, _, _, _⟩ := isDStablePair_iff_infDist.1 hstab
  rcases Set.eq_empty_or_nonempty (A ∩ B) with hemp | hAB
  · exact (isRegularPair_of_isDStablePair_of_inter_eq_empty hemp hstab).isBoundedlyRegularPair
  · by_contra hnotbreg
    exact not_isDStablePair_of_not_isBoundedlyRegularPair_of_inter_nonempty
      hAcl hAconv hBcl hBconv hAB hnotbreg hstab

/-- Every $d$-stable pair `(A, B)` satisfying `A ∩ B = ∅ ∨ (0 : H) ∉ interior (A - B)` is globally
regular (`IsRegularPair A B`). -/
theorem isRegularPair_of_isDStablePair_of_inter_eq_empty_or_zero_notMem_interior_sub {A B : Set H}
    (hcond : A ∩ B = ∅ ∨ (0 : H) ∉ interior (A - B)) (hstab : IsDStablePair A B) :
    IsRegularPair A B := by
  obtain ⟨_, hAcl, hAconv, _, hBcl, hBconv, _, _, _⟩ := isDStablePair_iff_infDist.1 hstab
  rcases Set.eq_empty_or_nonempty (A ∩ B) with hemp | hAB
  · exact isRegularPair_of_isDStablePair_of_inter_eq_empty hemp hstab
  · by_contra hnotreg
    exact not_isDStablePair_of_not_isRegularPair_of_zero_notMem_interior_sub hAcl hAconv hBcl hBconv
      hAB hnotreg (hcond.resolve_left (Set.nonempty_iff_ne_empty.1 hAB)) hstab

/-- Every $d$-stable pair `(A, B)` whose left best approximation set `bestApproxLeft A B` is
bounded is globally regular (`IsRegularPair A B`). -/
theorem isRegularPair_of_isDStablePair_of_isBounded {A B : Set H}
    (hE_bdd : Bornology.IsBounded (bestApproxLeft A B)) (hstab : IsDStablePair A B) :
    IsRegularPair A B :=
  (isRegularPair_iff_isBoundedlyRegularPair_of_isBounded hE_bdd).2
    (isBoundedlyRegularPair_of_isDStablePair hstab)

/-- Equivalence between regularity and $d$-stability when the best approximation sets
`bestApproxLeft A B` and `bestApproxRight A B` are bounded. -/
theorem isRegularPair_iff_isDStablePair_of_isBounded {A B : Set H}
    (hE_bdd : Bornology.IsBounded (bestApproxLeft A B))
    (hF_bdd : Bornology.IsBounded (bestApproxRight A B)) :
    IsRegularPair A B ↔ IsDStablePair A B :=
  ⟨fun hreg ↦ isDStablePair_of_isRegularPair_of_isBounded hreg hE_bdd hF_bdd,
    fun hstab ↦ isRegularPair_of_isDStablePair_of_isBounded hE_bdd hstab⟩

end IntersectingAndMainTheorem

end Papers.arxiv_2511_07953
