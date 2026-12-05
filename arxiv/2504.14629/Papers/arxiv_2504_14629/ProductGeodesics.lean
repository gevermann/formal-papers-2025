module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan N. Mikhailov, "New geodesic lines in
   the Gromov-Hausdorff class lying in the cloud of the real line", arXiv:2504.14629,
   https://arxiv.org/abs/2504.14629. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14629.Preliminaries

/-!
# $\ell^1$-Product Lower Bounds and Geodesic Lines in the Cloud of $\mathbb{R}$

This module formalizes the first half of Section 3 (`Main results`) of Ivan N. Mikhailov,
*New geodesic lines in the Gromov-Hausdorff class lying in the cloud of the real line*
(`arXiv:2504.14629`):

- **Theorem 4**: For an unbounded subset
  $A \subset \mathbb{R}$, any metric space $A' \in [A]$, any subset $B \subset \mathbb{R}$, and
  any bounded metric spaces $X, Y \in [\Delta_1]$,
  $$d_{\mathrm{GH}}(A' \times_{\ell^1} X, B \times_{\ell^1} Y) \ge
    \frac{\mathrm{diam}\,X - \mathrm{diam}\,Y}{2},$$
  proved via the $(2n + 1)$-step ladder construction in $A' \times_{\ell^1} X$, the order-separation
  lemma (`strictBetween_real_of_ladder`) for the corresponding points $b_{ij} \in B$, and the
  alternating telescoping estimate (`realizationEGHDist_prodL1_ge_diam_sub_div_two`,
  `ghDistReal_prodL1_ge_diam_sub_div_two`).
- **Corollary 1**: Symmetric lower bound
  $d_{\mathrm{GH}}(A \times_{\ell^1} X, B \times_{\ell^1} Y) \ge
  \left|\frac{\mathrm{diam}\,X - \mathrm{diam}\,Y}{2}\right|$ for unbounded $A, B \subset
  \mathbb{R}$ (`realizationEGHDist_prodL1_ge_abs_diam_sub_div_two`), and
  $d_{\mathrm{GH}}(A \times_{\ell^1} X, \mathbb{R}) \ge \frac{\mathrm{diam}\,X}{2}$ for
  $A \in [\mathbb{R}]$ (`realizationEGHDist_prodL1_real_ge_diam_div_two`).
- **Corollary 2**: Exact distance formula
  $d_{\mathrm{GH}}(A \times_{\ell^1} (t_1 X), A \times_{\ell^1} (t_2 X)) =
  \frac{|t_1 - t_2|}{2}\mathrm{diam}\,X$ for unbounded $A \subset \mathbb{R}$ and bounded $X$
  (`realizationEGHDist_prodL1_scaledMetric_eq`,
  `realizationEGHDist_prodL1_separationQuotient_scaledMetric_eq`).
- **Corollary 3 & Abstract Geodesic Line**: For any bounded metric space $X$, the curve
  $\{\mathbb{R}\} \cup \{t(\mathbb{R} \times_{\ell^1} X) : t \in (0, +\infty)\}$ in $[\mathbb{R}]$
  (`realL1RayCurve`), as well as $t \mapsto [A \times_{\ell^1} (tX)]$ in $[A]$ for any unbounded
  $A \subset \mathbb{R}$ (`genL1RayCurve`), is a geodesic in the Gromov–Hausdorff class
  (`dist_realL1RayCurve`, `isGeodesicSegment_realL1RayCurve`, `isometry_realL1RayCurve_unitSpeed`,
  `dist_genL1RayCurve`, `isGeodesicSegment_genL1RayCurve`).
- **Example 1**: Constant-shift metric spaces `MetricShift M c` ($M + c$), disproof of isometry
  and exact distance $d_{\mathrm{GH}}(P, Q) = c / 2$ for the paper's proposed spaces
  $P = (\mathbb{R} + c) \times_{\ell^1} [0, 1]$ and $Q = \mathbb{R} \times_{\ell^1} ([0, 1] + c)$
  (`not_isometry_id_example1`, `isEmpty_isometryEquiv_example1`, `realizationEGHDist_example1_eq`),
  and the repaired witness (`exists_repaired_example1`) showing that
  $d_{\mathrm{GH}}(A \times_{\ell^1} X, B \times_{\ell^1} Y) \ge
  |\mathrm{diam}\,X - \mathrm{diam}\,Y|/2$ fails in general when $A, B \in [\mathbb{R}]$ are not
  subsets of $\mathbb{R}$.

## Main declarations

- `realizationEGHDist_prodL1_ge_diam_sub_div_two`, `ghDistReal_prodL1_ge_diam_sub_div_two`:
  Theorem 4.
- `realizationEGHDist_prodL1_ge_abs_diam_sub_div_two`,
  `realizationEGHDist_prodL1_real_ge_diam_div_two`: Corollary 1.
- `realizationEGHDist_prodL1_scaledMetric_eq`,
  `realizationEGHDist_prodL1_separationQuotient_scaledMetric_eq`: Corollary 2.
- `realL1RayCurve`, `dist_realL1RayCurve`, `isGeodesicSegment_realL1RayCurve`,
  `isometry_realL1RayCurve_unitSpeed`, `genL1RayCurve`, `dist_genL1RayCurve`,
  `isGeodesicSegment_genL1RayCurve`: Corollary 3 and general-$A$ geodesic lines.
- `MetricShift`, `not_isometry_id_example1`, `isEmpty_isometryEquiv_example1`,
  `realizationEGHDist_example1_eq`, `exists_repaired_example1`: Example 1 counterexamples and
  repair.

## Source correspondence

- `main.tex`, Section 3 (`\section{Main results}`):
  - Theorem 4 (`\label{theorem: mainproductinequality}`, lines 278–415, including the unnumbered
    Lemma on lines 343–345 and Figures 1–2): `realizationEGHDist_prodL1_ge_diam_sub_div_two`,
    `ghDistReal_prodL1_ge_diam_sub_div_two`.
  - Corollary 1 (`\label{corollary: productinequalities}`, lines 417–431):
    `realizationEGHDist_prodL1_ge_abs_diam_sub_div_two`,
    `realizationEGHDist_prodL1_real_ge_diam_div_two`.
  - Corollary 2 (lines 433–439): `realizationEGHDist_prodL1_scaledMetric_eq`,
    `realizationEGHDist_prodL1_separationQuotient_scaledMetric_eq`.
  - Corollary 3 (lines 441–443) and Abstract/Introduction (lines 112, 142):
    `realL1RayCurve`, `dist_realL1RayCurve`, `isGeodesicSegment_realL1RayCurve`,
    `isometry_realL1RayCurve_unitSpeed`, `genL1RayCurve`, `dist_genL1RayCurve`,
    `isGeodesicSegment_genL1RayCurve`.
  - Example 1 (lines 447–451): `MetricShift`, `not_isometry_id_example1`,
    `isEmpty_isometryEquiv_example1`, `realizationEGHDist_example1_eq`,
    `exists_repaired_example1`.

## Formalization Notes

In Example 1 (`main.tex`, lines 447–451), the spaces $P = (\mathbb{R} + c) \times_{\ell^1} [0, 1]$
and $Q = \mathbb{R} \times_{\ell^1} ([0, 1] + c)$ ($c > 0$) are stated to be isometric via the
identity mapping, whereas $d_P((0, 0), (0, 1)) = 1 \ne 1 + c = d_Q((0, 0), (0, 1))$ and
$d_{\mathrm{GH}}(P, Q) = c / 2 = |\mathrm{diam}([0, 1]) - \mathrm{diam}([0, 1] + c)| / 2$.
Counterexamples (`not_isometry_id_example1`, `isEmpty_isometryEquiv_example1`,
`realizationEGHDist_example1_eq`) and the repaired Example 1 (`exists_repaired_example1`, taking
$A = \mathbb{R} \times_{\ell^1} [0, 1]$, $X = \Delta_1$, $B = \mathbb{R}$, $Y = [0, 1]$) are
proved below; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_14629

open Filter Metric Set Topology
open scoped ENNReal NNReal

universe u v

section UnboundedRealSequences

private lemma exists_gt_of_not_bddAbove {A : Set ℝ} (hA : ¬ BddAbove A) (M : ℝ) :
    ∃ x ∈ A, M < x := by
  by_contra h
  push Not at h
  exact hA ⟨M, h⟩

private lemma exists_lt_of_not_bddBelow {A : Set ℝ} (hA : ¬ BddBelow A) (M : ℝ) :
    ∃ x ∈ A, x < M := by
  by_contra h
  push Not at h
  exact hA ⟨M, h⟩

/-- Any unbounded subset of $\mathbb{R}$ is nonempty. -/
theorem nonempty_of_not_isBounded_real {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) :
    A.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  subst h
  exact hA Bornology.isBounded_empty

private lemma exists_strictMono_real_of_not_isBounded {A : Set ℝ} (hA : ¬ Bornology.IsBounded A)
    (m : ℕ) (Δ : ℝ) :
    ∃ p : Fin (m + 1) → ℝ, (∀ i, p i ∈ A) ∧ StrictMono p ∧
      ∀ k : Fin m, Δ < p k.succ - p k.castSucc := by
  have hAne : A.Nonempty := nonempty_of_not_isBounded_real hA
  have hnot_both : ¬ BddAbove A ∨ ¬ BddBelow A := by
    by_contra h
    push Not at h
    exact hA (Metric.isBounded_Icc (h.2.some) (h.1.some) |>.subset
      fun x hx ↦ ⟨h.2.choose_spec hx, h.1.choose_spec hx⟩)
  set step : ℝ := max Δ 0 + 1
  have hstep : Δ < step := by
    dsimp only [step]
    linarith [le_max_left Δ 0]
  rcases hnot_both with hub | hlb
  · have hnext : ∀ x : ℝ, ∃ y ∈ A, x + step < y := fun x ↦ exists_gt_of_not_bddAbove hub (x + step)
    let q : ℕ → ℝ := Nat.rec hAne.some (fun _ y ↦ (hnext y).choose)
    have hqA : ∀ k : ℕ, q k ∈ A := Nat.rec hAne.some_mem (fun k _ ↦ (hnext (q k)).choose_spec.1)
    have hq_step : ∀ k : ℕ, q k + step < q (k + 1) := fun k ↦ (hnext (q k)).choose_spec.2
    have hq_mono : StrictMono q := strictMono_nat_of_lt_succ fun k ↦ by
      have : 0 < step := by dsimp only [step]; linarith [le_max_right Δ 0]
      linarith [hq_step k]
    refine ⟨fun i ↦ q i.val, fun i ↦ hqA i.val, fun i j hij ↦ hq_mono hij, fun k ↦ ?_⟩
    simpa only [Fin.val_succ, Fin.val_castSucc] using
      hstep.trans (lt_sub_iff_add_lt'.mpr (hq_step k.val))
  · have hnext : ∀ x : ℝ, ∃ y ∈ A, y < x - step := fun x ↦ exists_lt_of_not_bddBelow hlb (x - step)
    let r : ℕ → ℝ := Nat.rec hAne.some (fun _ y ↦ (hnext y).choose)
    have hrA : ∀ k : ℕ, r k ∈ A := Nat.rec hAne.some_mem (fun k _ ↦ (hnext (r k)).choose_spec.1)
    have hr_step : ∀ k : ℕ, r (k + 1) < r k - step := fun k ↦ (hnext (r k)).choose_spec.2
    have hr_anti : StrictAnti r := strictAnti_nat_of_succ_lt fun k ↦ by
      have : 0 < step := by dsimp only [step]; linarith [le_max_right Δ 0]
      linarith [hr_step k]
    refine ⟨fun i ↦ r (m - i.val), fun i ↦ hrA (m - i.val), fun i j hij ↦ ?_, fun k ↦ ?_⟩
    · refine hr_anti ?_
      have hi : i.val < m + 1 := i.isLt
      have hj : j.val < m + 1 := j.isLt
      have hij' : i.val < j.val := hij
      omega
    · have hk : k.val < m := k.isLt
      have hidx : m - k.castSucc.val = (m - k.succ.val) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      dsimp only
      rw [hidx]
      linarith [hr_step (m - k.succ.val), hstep]

end UnboundedRealSequences

section LadderOrderLemmas

private def strictlyBetweenReal (u v w : ℝ) : Prop :=
  (u < v ∧ v < w) ∨ (w < v ∧ v < u)

private lemma abs_sub_le_max_of_not_strictlyBetween {u v w : ℝ}
    (h : ¬ strictlyBetweenReal u v w) :
    |u - w| ≤ max |u - v| |v - w| := by
  simp only [strictlyBetweenReal, not_or, not_and, not_lt] at h
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hwv : w ≤ v := h.1 huv
    rw [abs_of_neg (sub_neg.mpr huv), abs_of_nonneg (sub_nonneg.mpr hwv)]
    rcases le_total u w with huw | hwu
    · rw [abs_of_nonpos (sub_nonpos.mpr huw)]
      exact le_max_iff.mpr (Or.inl (by linarith))
    · rw [abs_of_nonneg (sub_nonneg.mpr hwu)]
      exact le_max_iff.mpr (Or.inr (by linarith))
  · exact le_max_right _ _
  · have hvw : v ≤ w := by
      by_contra hlt
      push Not at hlt
      linarith [h.2 hlt]
    rw [abs_of_pos (sub_pos.mpr hvu), abs_of_nonpos (sub_nonpos.mpr hvw)]
    rcases le_total u w with huw | hwu
    · rw [abs_of_nonpos (sub_nonpos.mpr huw)]
      exact le_max_iff.mpr (Or.inr (by linarith))
    · rw [abs_of_nonneg (sub_nonneg.mpr hwu)]
      exact le_max_iff.mpr (Or.inl (by linarith))

private lemma order_of_strictlyBetween_grid {m : ℕ} (hm : 2 ≤ m) (b : Fin (m + 1) → Fin 2 → ℝ)
    (h0m : b 0 0 < b (Fin.last m) 0)
    (hbet : ∀ {i j k : Fin (m + 1)}, i < j → j < k → ∀ α β γ : Fin 2,
      strictlyBetweenReal (b i α) (b j β) (b k γ)) :
    ∀ {r s : Fin (m + 1)}, r < s → ∀ α β : Fin 2, b r α < b s β := by
  have hmid : ∀ {j : Fin (m + 1)}, (0 : Fin (m + 1)) < j → j < Fin.last m → ∀ β : Fin 2,
      b 0 0 < b j β ∧ b j β < b (Fin.last m) 0 := by
    intro j hj0 hjm β
    rcases hbet hj0 hjm 0 β 0 with h1 | h2
    · exact h1
    · exfalso; linarith [h2.1, h2.2, h0m]
  let i₁ : Fin (m + 1) := ⟨1, by omega⟩
  have hi₁0 : (0 : Fin (m + 1)) < i₁ := Fin.mk_lt_mk.mpr zero_lt_one
  have hi₁m : i₁ < Fin.last m := Fin.mk_lt_mk.mpr (by omega)
  have h0_i₁ : b 0 0 < b i₁ 0 ∧ b i₁ 0 < b (Fin.last m) 0 := hmid hi₁0 hi₁m 0
  intro r s hrs α β
  rcases lt_or_eq_of_le (Fin.le_last s) with hsm | rfl
  · rcases eq_or_lt_of_le (Fin.zero_le r) with rfl | hr0
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hrs) with hs1 | hs1
      · have hs_eq : s = i₁ := Fin.ext hs1.symm
        subst hs_eq
        rcases hbet hi₁0 hi₁m α β 0 with h1 | h2
        · exact h1.1
        · exfalso; linarith [h2.1, (hmid hi₁0 hi₁m β).2]
      · have hs0 : (0 : Fin (m + 1)) < s := lt_trans hi₁0 hs1
        rcases hbet hs0 hsm α β 0 with h1 | h2
        · exact h1.1
        · exfalso; linarith [h2.1, (hmid hs0 hsm β).2]
    · have hs0 : (0 : Fin (m + 1)) < s := lt_trans hr0 hrs
      rcases hbet hrs hsm α β 0 with h1 | h2
      · exact h1.1
      · exfalso; linarith [h2.1, (hmid hs0 hsm β).2]
  · rcases eq_or_lt_of_le (Fin.zero_le r) with rfl | hr0
    · have h0α_i₁ : b 0 α < b i₁ 0 := by
        rcases hbet hi₁0 hi₁m α 0 0 with h1 | h2
        · exact h1.1
        · exfalso; linarith [h2.1, h0_i₁.2]
      have hi₁_mβ : b i₁ 0 < b (Fin.last m) β := by
        rcases hbet hi₁0 hi₁m 0 0 β with h1 | h2
        · exact h1.2
        · exfalso; linarith [h2.2, h0_i₁.1]
      exact h0α_i₁.trans hi₁_mβ
    · rcases hbet hr0 hrs 0 α β with h1 | h2
      · exact h1.2
      · exfalso; linarith [h2.2, (hmid hr0 hrs α).1]

private def flipFin2 (j : Fin 2) : Fin 2 :=
  if j = 0 then 1 else 0

private lemma flipFin2_ne (j : Fin 2) : flipFin2 j ≠ j := by
  fin_cases j <;> decide

private lemma fin2_pair_eq {X : Type*} [PseudoMetricSpace X] (x₀ x₁ : X) (j : Fin 2) :
    let x : Fin 2 → X := fun k ↦ if k = 0 then x₀ else x₁
    dist (x j) (x (flipFin2 j)) = dist x₀ x₁ := by
  fin_cases j <;> simp [flipFin2, dist_comm]

end LadderOrderLemmas

section MainProductInequality

private lemma distortion_prodL1_ge_of_unbounded {A : Set ℝ} (hA : ¬ Bornology.IsBounded A)
    {A' : Type*} [MetricSpace A'] (hA' : InSameCloud A' A)
    (B : Set ℝ) {X Y : Type*} [MetricSpace X] [MetricSpace Y] [BoundedSpace Y]
    {R : Set (Metric.ProdL1 A' X × Metric.ProdL1 B Y)} (hR : Metric.IsCorrespondence R)
    (hRfin : Metric.edistortion R ≠ ⊤) :
    Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y) ≤ Metric.distortion R := by
  set c : ℝ := Metric.distortion R
  set DY : ℝ := Metric.diam (Set.univ : Set Y)
  have hc0 : 0 ≤ c := Metric.distortion_nonneg R
  have hDY0 : 0 ≤ DY := Metric.diam_nonneg
  suffices hdiam : Metric.diam (Set.univ : Set X) ≤ c + DY by linarith
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x₀ _ x₁ _ ↦ ?_
  set t : ℝ := dist x₀ x₁
  have ht0 : 0 ≤ t := dist_nonneg
  have hAA' : Metric.correspondenceEGHDist A A' < ⊤ := by
    rw [Metric.correspondenceEGHDist_comm, ← inSameCloud_iff]
    exact hA'
  have h2lt : (⨅ (S : Set (A × A')) (_ : Metric.IsCorrespondence S), Metric.edistortion S) < ⊤ := by
    have hmul : 2 * Metric.correspondenceEGHDist A A' < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofNat_lt_top hAA'
    rwa [Metric.correspondenceEGHDist_def, mul_comm,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hmul
  obtain ⟨S, hS⟩ := iInf_lt_iff.mp h2lt
  obtain ⟨hSc, hSlt⟩ := iInf_lt_iff.mp hS
  have hSfin : Metric.edistortion S ≠ ⊤ := hSlt.ne
  set w : ℝ := Metric.distortion S
  have hw0 : 0 ≤ w := Metric.distortion_nonneg S
  have hstep_n : ∀ n : ℕ, 1 ≤ n →
      (2 * (n : ℝ)) * t ≤ (2 * (n : ℝ) + 1) * c + 2 * w + (2 * (n : ℝ)) * DY := by
    intro n hn
    set m : ℕ := 2 * n
    have hm_def : m = 2 * n := rfl
    have hm2 : 2 ≤ m := by omega
    set Δ : ℝ := 100 * (t + c + w + DY)
    obtain ⟨p, hpA, hp_mono, hp_gap⟩ := exists_strictMono_real_of_not_isBounded hA m Δ
    have hp_sub_gap : ∀ {i k : Fin (m + 1)}, i < k → Δ < p k - p i := by
      intro i k hik
      have hi1 : i.val + 1 ≤ k.val := Nat.succ_le_of_lt hik
      let j₀ : Fin m := ⟨i.val, by omega⟩
      have hj₀_cast : j₀.castSucc = i := Fin.ext rfl
      have hj₀_succ : j₀.succ ≤ k := Fin.mk_le_mk.mpr hi1
      have hle : p j₀.succ ≤ p k := hp_mono.monotone hj₀_succ
      have hgap0 : Δ < p j₀.succ - p i := by
        simpa [hj₀_cast] using hp_gap j₀
      linarith
    let a : Fin (m + 1) → A' := fun i ↦ (hSc.1 ⟨p i, hpA i⟩).choose
    have haS : ∀ i : Fin (m + 1), (⟨p i, hpA i⟩, a i) ∈ S :=
      fun i ↦ (hSc.1 ⟨p i, hpA i⟩).choose_spec
    let x : Fin 2 → X := fun j ↦ if j = 0 then x₀ else x₁
    have hx_flip : ∀ j : Fin 2, dist (x j) (x (flipFin2 j)) = t := fun j ↦ fin2_pair_eq x₀ x₁ j
    let A_pt : Fin (m + 1) → Fin 2 → Metric.ProdL1 A' X := fun i j ↦ ⟨a i, x j⟩
    let B_pt : Fin (m + 1) → Fin 2 → Metric.ProdL1 B Y := fun i j ↦ (hR.1 (A_pt i j)).choose
    have hBR : ∀ i j, (A_pt i j, B_pt i j) ∈ R := fun i j ↦ (hR.1 (A_pt i j)).choose_spec
    let b : Fin (m + 1) → Fin 2 → ℝ := fun i j ↦ ((B_pt i j).fst : ℝ)
    have hb_bounds : ∀ i k α γ,
        dist (B_pt i α) (B_pt k γ) - DY ≤ |b i α - b k γ| ∧
          |b i α - b k γ| ≤ dist (B_pt i α) (B_pt k γ) := by
      intro i k α γ
      have hdist : dist (B_pt i α) (B_pt k γ) =
          |b i α - b k γ| + dist (B_pt i α).snd (B_pt k γ).snd := by
        rw [Metric.ProdL1.dist_eq, Subtype.dist_eq, Real.dist_eq]
      have hy : 0 ≤ dist (B_pt i α).snd (B_pt k γ).snd ∧
          dist (B_pt i α).snd (B_pt k γ).snd ≤ DY :=
        ⟨dist_nonneg, Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial⟩
      exact ⟨by linarith, by linarith⟩
    have ha_bounds : ∀ i k : Fin (m + 1),
        dist (p i) (p k) - w ≤ dist (a i) (a k) ∧ dist (a i) (a k) ≤ dist (p i) (p k) + w := by
      intro i k
      have h' := abs_le.mp (by
        simpa [Subtype.dist_eq] using Metric.abs_dist_sub_le_distortion hSfin (haS i) (haS k))
      exact ⟨by linarith, by linarith⟩
    have hAB_bounds : ∀ i k α γ,
        dist (A_pt i α) (A_pt k γ) - c ≤ dist (B_pt i α) (B_pt k γ) ∧
          dist (B_pt i α) (B_pt k γ) ≤ dist (A_pt i α) (A_pt k γ) + c := by
      intro i k α γ
      have h := abs_le.mp (Metric.abs_dist_sub_le_distortion hRfin (hBR i α) (hBR k γ))
      exact ⟨by linarith, by linarith⟩
    have hA_pt_bounds : ∀ i k α γ,
        dist (a i) (a k) ≤ dist (A_pt i α) (A_pt k γ) ∧
          dist (A_pt i α) (A_pt k γ) ≤ dist (a i) (a k) + t := by
      intro i k α γ
      have hx_le : dist (x α) (x γ) ≤ t := by
        fin_cases α <;> fin_cases γ <;> simp [x, t, dist_comm]
      rw [Metric.ProdL1.dist_eq]
      exact ⟨by linarith [dist_nonneg (x := x α) (y := x γ)], by linarith⟩
    have hbet : ∀ {i j k : Fin (m + 1)}, i < j → j < k → ∀ α β γ : Fin 2,
        strictlyBetweenReal (b i α) (b j β) (b k γ) := by
      intro i j k hij hjk α β γ
      by_contra hnot
      have hik : i < k := lt_trans hij hjk
      have hpik : dist (p i) (p k) = p k - p i := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hp_mono hik)), neg_sub]
      have hpij : dist (p i) (p j) = p j - p i := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hp_mono hij)), neg_sub]
      have hpjk : dist (p j) (p k) = p k - p j := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hp_mono hjk)), neg_sub]
      have hlb : (p k - p i) - (DY + c + w) ≤ |b i α - b k γ| := by
        linarith [(hb_bounds i k α γ).1, (hAB_bounds i k α γ).1,
          (hA_pt_bounds i k α γ).1, (ha_bounds i k).1, hpik]
      have hub1 : |b i α - b j β| ≤ (p j - p i) + (w + t + c) := by
        linarith [(hb_bounds i j α β).2, (hAB_bounds i j α β).2,
          (hA_pt_bounds i j α β).2, (ha_bounds i j).2, hpij]
      have hub2 : |b j β - b k γ| ≤ (p k - p j) + (w + t + c) := by
        linarith [(hb_bounds j k β γ).2, (hAB_bounds j k β γ).2,
          (hA_pt_bounds j k β γ).2, (ha_bounds j k).2, hpjk]
      have hmax : |b i α - b k γ| ≤ max |b i α - b j β| |b j β - b k γ| :=
        abs_sub_le_max_of_not_strictlyBetween hnot
      have hgap_ij : 2 * (w + t + c + DY) < p j - p i := by
        have := hp_sub_gap hij; dsimp only [Δ] at this; linarith
      have hgap_jk : 2 * (w + t + c + DY) < p k - p j := by
        have := hp_sub_gap hjk; dsimp only [Δ] at this; linarith
      rcases le_max_iff.mp hmax with h1 | h2 <;> linarith
    have h0m_ne : b 0 0 ≠ b (Fin.last m) 0 := by
      have h0m_lt : (0 : Fin (m + 1)) < Fin.last m := by
        rw [Fin.lt_def, Fin.val_zero, Fin.val_last]
        omega
      have hp0m : dist (p 0) (p (Fin.last m)) = p (Fin.last m) - p 0 := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hp_mono h0m_lt)), neg_sub]
      have hlb : (p (Fin.last m) - p 0) - (DY + c + w) ≤ |b 0 0 - b (Fin.last m) 0| := by
        linarith [(hb_bounds 0 (Fin.last m) 0 0).1, (hAB_bounds 0 (Fin.last m) 0 0).1,
          (hA_pt_bounds 0 (Fin.last m) 0 0).1, (ha_bounds 0 (Fin.last m)).1, hp0m]
      have hgap0m : DY + c + w < p (Fin.last m) - p 0 := by
        have := hp_sub_gap h0m_lt; dsimp only [Δ] at this; linarith
      intro heq
      rw [heq, sub_self, abs_zero] at hlb
      linarith
    let sgn : ℝ := if b 0 0 < b (Fin.last m) 0 then 1 else -1
    let b' : Fin (m + 1) → Fin 2 → ℝ := fun i j ↦ sgn * b i j
    have hb'_abs : ∀ i k α γ, |b' i α - b' k γ| = |b i α - b k γ| := by
      intro i k α γ
      dsimp only [b', sgn]
      split_ifs
      · simp
      · rw [show -1 * b i α - -1 * b k γ = -(b i α - b k γ) by ring, abs_neg]
    have hb'_0m : b' 0 0 < b' (Fin.last m) 0 := by
      dsimp only [b', sgn]
      split_ifs with hlt
      · simpa using hlt
      · have hgt : b (Fin.last m) 0 < b 0 0 := lt_of_le_of_ne (not_lt.mp hlt) h0m_ne.symm
        linarith
    have hb'_bet : ∀ {i j k : Fin (m + 1)}, i < j → j < k → ∀ α β γ : Fin 2,
        strictlyBetweenReal (b' i α) (b' j β) (b' k γ) := by
      intro i j k hij hjk α β γ
      dsimp only [b', sgn]
      split_ifs
      · simpa using hbet hij hjk α β γ
      · rcases hbet hij hjk α β γ with h1 | h2
        · exact Or.inr ⟨by linarith [h1.2], by linarith [h1.1]⟩
        · exact Or.inl ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have hb'_ord : ∀ {r s : Fin (m + 1)}, r < s → ∀ α β : Fin 2, b' r α < b' s β :=
      order_of_strictlyBetween_grid hm2 b' hb'_0m hb'_bet
    let idx : ℕ → Fin 2 := fun k ↦ if Even k then 0 else flipFin2 0
    have hidx_succ : ∀ k : ℕ, idx (k + 1) = flipFin2 (idx k) := by
      intro k
      dsimp only [idx]
      by_cases hk : Even k
      · simp [hk, show ¬ Even (k + 1) by simpa [Nat.even_add_one] using hk]
      · simp [hk, Nat.even_add_one.mpr hk, flipFin2]
    let seq : ℕ → ℝ := fun k ↦
      if hk : k < m + 1 then b' ⟨k, hk⟩ (idx k) else b' (Fin.last m) (idx m)
    have hseq_step : ∀ k : Fin m,
        seq (k.1 + 1) - seq k.1 = |b k.castSucc (idx k.1) - b k.succ (idx (k.1 + 1))| := by
      intro k
      have hk1 : k.1 < m + 1 := Nat.lt_succ_of_lt k.2
      have hk2 : k.1 + 1 < m + 1 := Nat.succ_lt_succ k.2
      have hlt_fin : k.castSucc < k.succ := Fin.castSucc_lt_succ
      have hlt_b' : b' k.castSucc (idx k.1) < b' k.succ (idx (k.1 + 1)) :=
        hb'_ord hlt_fin (idx k.1) (idx (k.1 + 1))
      have hseq_k : seq k.1 = b' k.castSucc (idx k.1) := by
        dsimp only [seq]
        simp [hk1]
        rfl
      have hseq_k1 : seq (k.1 + 1) = b' k.succ (idx (k.1 + 1)) := by
        dsimp only [seq]
        simp [hk2]
        rfl
      rw [hseq_k1, hseq_k, ← hb'_abs k.castSucc k.succ (idx k.1) (idx (k.1 + 1)),
        abs_of_neg (sub_neg.mpr hlt_b'), neg_sub]
    have htele : ∑ k : Fin m, |b k.castSucc (idx k.1) - b k.succ (idx (k.1 + 1))| =
        |b 0 (idx 0) - b (Fin.last m) (idx m)| := by
      simp_rw [← hseq_step]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ seq (k + 1) - seq k), Finset.sum_range_sub seq m]
      have hm_lt : m < m + 1 := Nat.lt_succ_self m
      have h0_lt : 0 < m + 1 := Nat.zero_lt_succ m
      have hseq_m : seq m = b' (Fin.last m) (idx m) := by
        dsimp only [seq]
        simp [hm_lt]
        rfl
      have hseq_0 : seq 0 = b' 0 (idx 0) := by
        dsimp only [seq]
        simp [h0_lt]
      have h0m_fin : (0 : Fin (m + 1)) < Fin.last m := by
        rw [Fin.lt_def, Fin.val_zero, Fin.val_last]
        omega
      have hlt0m : b' 0 (idx 0) < b' (Fin.last m) (idx m) :=
        hb'_ord h0m_fin (idx 0) (idx m)
      rw [hseq_m, hseq_0, ← hb'_abs 0 (Fin.last m) (idx 0) (idx m),
        abs_of_neg (sub_neg.mpr hlt0m), neg_sub]
    have hstep_lb : ∀ k : Fin m,
        dist (a k.castSucc) (a k.succ) + (t - c - DY) ≤
          |b k.castSucc (idx k.1) - b k.succ (idx (k.1 + 1))| := by
      intro k
      have hA_eq : dist (A_pt k.castSucc (idx k.1)) (A_pt k.succ (idx (k.1 + 1))) =
          dist (a k.castSucc) (a k.succ) + t := by
        rw [Metric.ProdL1.dist_eq, hidx_succ k.1, hx_flip (idx k.1)]
      linarith [(hb_bounds k.castSucc k.succ (idx k.1) (idx (k.1 + 1))).1,
        (hAB_bounds k.castSucc k.succ (idx k.1) (idx (k.1 + 1))).1, hA_eq]
    have hsum_lb : (∑ k : Fin m, dist (a k.castSucc) (a k.succ)) +
        (m : ℝ) * (t - c - DY) ≤ |b 0 (idx 0) - b (Fin.last m) (idx m)| := by
      rw [← htele]
      have hconst : ∑ _k : Fin m, (t - c - DY) = (m : ℝ) * (t - c - DY) := by
        simp
        ring
      rw [← hconst, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ hstep_lb k
    let aseq : ℕ → A' := fun k ↦ if hk : k < m + 1 then a ⟨k, hk⟩ else a (Fin.last m)
    have htri_a : dist (a 0) (a (Fin.last m)) ≤
        ∑ k : Fin m, dist (a k.castSucc) (a k.succ) := by
      have hle := dist_le_range_sum_dist aseq m
      have ha0 : aseq 0 = a 0 := by
        dsimp only [aseq]
        simp [Nat.zero_lt_succ m]
      have ham : aseq m = a (Fin.last m) := by
        dsimp only [aseq]
        simp [Nat.lt_succ_self m]
        rfl
      rw [ha0, ham, ← Fin.sum_univ_eq_sum_range] at hle
      refine hle.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      have hk1 : aseq k.1 = a k.castSucc := by
        dsimp only [aseq]
        simp [Nat.lt_succ_of_lt k.2]
        rfl
      have hk2 : aseq (k.1 + 1) = a k.succ := by
        dsimp only [aseq]
        simp [Nat.succ_lt_succ k.2]
        rfl
      rw [hk1, hk2]
    have h0m_lt : (0 : Fin (m + 1)) < Fin.last m := by
      rw [Fin.lt_def, Fin.val_zero, Fin.val_last]
      omega
    have hp0m : dist (p 0) (p (Fin.last m)) = p (Fin.last m) - p 0 := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hp_mono h0m_lt)), neg_sub]
    have hA_end : dist (A_pt 0 (idx 0)) (A_pt (Fin.last m) (idx m)) ≤
        dist (a 0) (a (Fin.last m)) + t := (hA_pt_bounds 0 (Fin.last m) (idx 0) (idx m)).2
    have hA_end_eq : dist (A_pt 0 (idx 0)) (A_pt (Fin.last m) (idx m)) =
        dist (a 0) (a (Fin.last m)) + dist (x (idx 0)) (x (idx m)) := rfl
    have hub_end : |b 0 (idx 0) - b (Fin.last m) (idx m)| ≤
        c + dist (a 0) (a (Fin.last m)) + dist (x (idx 0)) (x (idx m)) := by
      linarith [(hb_bounds 0 (Fin.last m) (idx 0) (idx m)).2,
        (hAB_bounds 0 (Fin.last m) (idx 0) (idx m)).2, hA_end_eq]
    have hx_end_le : dist (x (idx 0)) (x (idx m)) ≤ t := by
      dsimp only [x, t]
      split_ifs
      · simp
      · exact le_rfl
      · exact (dist_comm x₁ x₀).le
      · simp
    have hidx_even : idx m = idx 0 := by
      dsimp only [idx, m]
      simp
    have hA_end_exact : dist (A_pt 0 (idx 0)) (A_pt (Fin.last m) (idx m)) =
        dist (a 0) (a (Fin.last m)) := by
      rw [hA_end_eq, hidx_even, dist_self, add_zero]
    have hub_end_exact : |b 0 (idx 0) - b (Fin.last m) (idx m)| ≤
        c + w + (p (Fin.last m) - p 0) := by
      linarith [(hb_bounds 0 (Fin.last m) (idx 0) (idx m)).2,
        (hAB_bounds 0 (Fin.last m) (idx 0) (idx m)).2, hA_end_exact,
        (ha_bounds 0 (Fin.last m)).2, hp0m]
    have hlb_end_exact : (p (Fin.last m) - p 0) - w + (m : ℝ) * (t - c - DY) ≤
        |b 0 (idx 0) - b (Fin.last m) (idx m)| := by
      linarith [hsum_lb, htri_a, (ha_bounds 0 (Fin.last m)).1, hp0m]
    have hm_cast : (m : ℝ) = 2 * (n : ℝ) := by
      dsimp only [m]
      push_cast
      ring
    rw [hm_cast] at hlb_end_exact
    have hexpand : 2 * (n : ℝ) * (t - c - DY) =
        2 * (n : ℝ) * t - 2 * (n : ℝ) * c - 2 * (n : ℝ) * DY := by
      ring
    linarith
  by_contra hgt
  push Not at hgt
  set δ : ℝ := t - (c + DY)
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((c + 2 * w) / (2 * δ))
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_left N 1)
  have hdiv : (c + 2 * w) / (2 * δ) < (n : ℝ) := lt_of_lt_of_le hN hN_le
  have hmul : c + 2 * w < 2 * (n : ℝ) * δ := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hdiv
    linarith
  have hstep := hstep_n n hn1
  have hmul' : c + 2 * w < 2 * (n : ℝ) * t - 2 * (n : ℝ) * c - 2 * (n : ℝ) * DY := by
    dsimp only [δ] at hmul
    linarith
  linarith

/-- Theorem 4 (`\label{theorem: mainproductinequality}`, extended form): suppose $A' \in [A]$,
$A \subset \mathbb{R}$ is an unbounded subset, $B \subset \mathbb{R}$, and $X, Y \in [\Delta_1]$.
Then $d_{\mathrm{GH}}(A' \times_{\ell^1} X, B \times_{\ell^1} Y) \ge
\frac{\mathrm{diam}\,X - \mathrm{diam}\,Y}{2}$. -/
theorem realizationEGHDist_prodL1_ge_diam_sub_div_two {A : Set ℝ} (hA : ¬ Bornology.IsBounded A)
    {A' : Type*} [MetricSpace A'] (hA' : InSameCloud A' A)
    (B : Set ℝ) {X Y : Type*} [MetricSpace X] [MetricSpace Y] [BoundedSpace Y] :
    ENNReal.ofReal ((Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)) / 2) ≤
      Metric.realizationEGHDist (Metric.ProdL1 A' X) (Metric.ProdL1 B Y) := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist, Metric.correspondenceEGHDist_def,
    ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  gcongr
  refine le_iInf₂ fun R hR ↦ ?_
  by_cases hRfin : Metric.edistortion R = ⊤
  · rw [hRfin]; exact le_top
  rw [← Metric.ofReal_distortion hRfin]
  exact ENNReal.ofReal_le_ofReal (distortion_prodL1_ge_of_unbounded hA hA' B hR hRfin)

/-- Theorem 4 (`\label{theorem: mainproductinequality}`, real-valued form when at finite
Gromov–Hausdorff distance): $d_{\mathrm{GH}}(A' \times_{\ell^1} X, B \times_{\ell^1} Y) \ge
\frac{\mathrm{diam}\,X - \mathrm{diam}\,Y}{2}$. -/
theorem ghDistReal_prodL1_ge_diam_sub_div_two {A : Set ℝ} (hA : ¬ Bornology.IsBounded A)
    {A' : Type*} [MetricSpace A'] (hA' : InSameCloud A' A)
    (B : Set ℝ) {X Y : Type*} [MetricSpace X] [MetricSpace Y] [BoundedSpace Y]
    (hfin : InSameCloud (Metric.ProdL1 A' X) (Metric.ProdL1 B Y)) :
    (Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)) / 2 ≤
      ghDistReal (Metric.ProdL1 A' X) (Metric.ProdL1 B Y) := by
  rcases le_or_gt
      ((Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)) / 2) 0 with hd | hd
  · exact hd.trans (ghDistReal_nonneg _ _)
  · rw [ghDistReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp
      (realizationEGHDist_prodL1_ge_diam_sub_div_two hA hA' B)

/-- Corollary 1(1): suppose $A, B \subset \mathbb{R}$
are unbounded subsets and $X, Y \in [\Delta_1]$. Then
$d_{\mathrm{GH}}(A \times_{\ell^1} X, B \times_{\ell^1} Y) \ge
\left|\frac{\mathrm{diam}\,X - \mathrm{diam}\,Y}{2}\right|$. -/
theorem realizationEGHDist_prodL1_ge_abs_diam_sub_div_two {A B : Set ℝ}
    (hA : ¬ Bornology.IsBounded A) (hB : ¬ Bornology.IsBounded B)
    {X Y : Type*} [MetricSpace X] [BoundedSpace X] [MetricSpace Y] [BoundedSpace Y] :
    ENNReal.ofReal (|(Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)) / 2|) ≤
      Metric.realizationEGHDist (Metric.ProdL1 A X) (Metric.ProdL1 B Y) := by
  have : Nonempty A := (nonempty_of_not_isBounded_real hA).to_subtype
  have : Nonempty B := (nonempty_of_not_isBounded_real hB).to_subtype
  have hAA : InSameCloud A A := by simp
  have hBB : InSameCloud B B := by simp
  rcases le_total (Metric.diam (Set.univ : Set Y)) (Metric.diam (Set.univ : Set X)) with h | h
  · rw [abs_of_nonneg (by linarith)]
    exact realizationEGHDist_prodL1_ge_diam_sub_div_two hA hAA B
  · have hneg :
        -((Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)) / 2) =
          (Metric.diam (Set.univ : Set Y) - Metric.diam (Set.univ : Set X)) / 2 := by
      ring
    rw [abs_of_nonpos (by linarith), hneg, Metric.realizationEGHDist_comm]
    exact realizationEGHDist_prodL1_ge_diam_sub_div_two hB hBB A

/-- Corollary 1(2): if $A \in [\mathbb{R}]$ and
$X \in [\Delta_1]$, then $d_{\mathrm{GH}}(A \times_{\ell^1} X, \mathbb{R}) \ge
\frac{\mathrm{diam}\,X}{2}$. -/
theorem realizationEGHDist_prodL1_real_ge_diam_div_two {A : Type*} [MetricSpace A]
    (hA : InSameCloud A ℝ) {X : Type*} [MetricSpace X] :
    ENNReal.ofReal (Metric.diam (Set.univ : Set X) / 2) ≤
      Metric.realizationEGHDist (Metric.ProdL1 A X) ℝ := by
  have hR_unb : ¬ Bornology.IsBounded (Set.univ : Set ℝ) := by
    intro hb
    obtain ⟨C, hC⟩ := hb.subset_closedBall 0
    have hmem : max C 0 + 1 ∈ Set.univ := Set.mem_univ _
    have hdist := Metric.mem_closedBall.mp (hC hmem)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [le_max_right C 0])] at hdist
    linarith [le_max_left C 0]
  let eUniv : (Set.univ : Set ℝ) ≃ᵢ ℝ :=
    ⟨⟨fun u : Set.univ ↦ (u : ℝ), fun r ↦ ⟨r, Set.mem_univ r⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩, Isometry.of_dist_eq fun _ _ ↦ rfl⟩
  have hA' : InSameCloud A (Set.univ : Set ℝ) := by
    rw [inSameCloud_def, Metric.realizationEGHDist_eq_correspondenceEGHDist,
      Metric.correspondenceEGHDist_isometryEquiv_right eUniv,
      ← Metric.realizationEGHDist_eq_correspondenceEGHDist]
    exact hA
  have hdiam_punit : Metric.diam (Set.univ : Set PUnit.{1}) = 0 :=
    le_antisymm
      (Metric.diam_le_of_forall_dist_le le_rfl fun x _ y _ ↦ by
        rw [Subsingleton.elim x y, dist_self])
      Metric.diam_nonneg
  have hstep := realizationEGHDist_prodL1_ge_diam_sub_div_two hR_unb hA'
    (Set.univ : Set ℝ) (X := X) (Y := PUnit.{1})
  rw [hdiam_punit, sub_zero] at hstep
  have eR : Metric.ProdL1 (Set.univ : Set ℝ) PUnit.{1} ≃ᵢ ℝ :=
    (Metric.ProdL1.isometryEquivOfIsometryEquiv eUniv
      (IsometryEquiv.refl PUnit.{1})).trans Metric.ProdL1.realPUnitIsometryEquiv
  rwa [Metric.realizationEGHDist_eq_correspondenceEGHDist,
    Metric.correspondenceEGHDist_isometryEquiv_right eR,
    ← Metric.realizationEGHDist_eq_correspondenceEGHDist] at hstep

/-- Real-valued form of Corollary 1(2). -/
theorem ghDistReal_prodL1_real_ge_diam_div_two {A : Type*} [MetricSpace A]
    (hA : InSameCloud A ℝ) {X : Type*} [MetricSpace X] [Nonempty X] [BoundedSpace X] :
    Metric.diam (Set.univ : Set X) / 2 ≤ ghDistReal (Metric.ProdL1 A X) ℝ := by
  have hfin : Metric.realizationEGHDist (Metric.ProdL1 A X) ℝ < ⊤ := by
    have eR : Metric.ProdL1 ℝ PUnit.{1} ≃ᵢ ℝ := Metric.ProdL1.realPUnitIsometryEquiv
    have hRP : Metric.realizationEGHDist (Metric.ProdL1 ℝ PUnit.{1}) ℝ = 0 := by
      rw [Metric.realizationEGHDist_eq_correspondenceEGHDist]
      exact Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv eR
    have hXP : Metric.realizationEGHDist X PUnit.{1} < ⊤ := by
      rw [Metric.realizationEGHDist_eq_correspondenceEGHDist,
        Metric.correspondenceEGHDist_punit_lt_top_iff]
      infer_instance
    refine (Metric.realizationEGHDist_triangle _ (Metric.ProdL1 ℝ PUnit.{1}) ℝ).trans_lt ?_
    rw [hRP, add_zero]
    exact realizationEGHDist_prodL1_le.trans_lt (ENNReal.add_lt_top.mpr ⟨hA, hXP⟩)
  rw [ghDistReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp
    (realizationEGHDist_prodL1_real_ge_diam_div_two hA)

end MainProductInequality

section GeodesicLinesInCloud

/-- Corollary 2 (positive scales): for a bounded nonempty metric space $X$, an unbounded subset
$A \subset \mathbb{R}$, and $t_1, t_2 > 0$,
$d_{\mathrm{GH}}(A \times_{\ell^1} (t_1 X), A \times_{\ell^1} (t_2 X)) =
\frac{|t_1 - t_2|}{2}\mathrm{diam}\,X$. -/
theorem realizationEGHDist_prodL1_scaledMetric_eq {X : Type u} [MetricSpace X]
    [BoundedSpace X] {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) (t₁ t₂ : ℝ≥0)
    [NeZero t₁] [NeZero t₂] :
    Metric.realizationEGHDist (Metric.ProdL1 A (Metric.ScaledMetric t₁ X))
        (Metric.ProdL1 A (Metric.ScaledMetric t₂ X)) =
      ENNReal.ofReal (|(t₁ : ℝ) - (t₂ : ℝ)| * Metric.diam (Set.univ : Set X) / 2) := by
  have : Nonempty A := (nonempty_of_not_isBounded_real hA).to_subtype
  have hAA : InSameCloud A A := by simp
  refine le_antisymm ?_ ?_
  · calc
      Metric.realizationEGHDist (Metric.ProdL1 A (Metric.ScaledMetric t₁ X))
          (Metric.ProdL1 A (Metric.ScaledMetric t₂ X))
        ≤ Metric.realizationEGHDist A A +
            Metric.realizationEGHDist (Metric.ScaledMetric t₁ X) (Metric.ScaledMetric t₂ X) :=
          realizationEGHDist_prodL1_le
      _ = ENNReal.ofReal (|(t₁ : ℝ) - (t₂ : ℝ)| * Metric.diam (Set.univ : Set X) / 2) := by
          rw [Metric.realizationEGHDist_self, zero_add, realizationEGHDist_scaledMetric_self]
  · rcases le_total (t₂ : ℝ) (t₁ : ℝ) with h | h
    · have hdiam :
          (Metric.diam (Set.univ : Set (Metric.ScaledMetric t₁ X)) -
            Metric.diam (Set.univ : Set (Metric.ScaledMetric t₂ X))) / 2 =
          |(t₁ : ℝ) - (t₂ : ℝ)| * Metric.diam (Set.univ : Set X) / 2 := by
        rw [Metric.ScaledMetric.diam_univ, Metric.ScaledMetric.diam_univ, ← sub_mul,
          abs_of_nonneg (sub_nonneg.mpr h)]
      rw [← hdiam]
      exact realizationEGHDist_prodL1_ge_diam_sub_div_two hA hAA A
    · have hdiam :
          (Metric.diam (Set.univ : Set (Metric.ScaledMetric t₂ X)) -
            Metric.diam (Set.univ : Set (Metric.ScaledMetric t₁ X))) / 2 =
          |(t₁ : ℝ) - (t₂ : ℝ)| * Metric.diam (Set.univ : Set X) / 2 := by
        rw [Metric.ScaledMetric.diam_univ, Metric.ScaledMetric.diam_univ, ← sub_mul,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      rw [← hdiam, Metric.realizationEGHDist_comm]
      exact realizationEGHDist_prodL1_ge_diam_sub_div_two hA hAA A

/-- Corollary 2 (all $t_1, t_2 \ge 0$ via metric identification at $0$): for a bounded nonempty
metric space $X$ and an unbounded subset $A \subset \mathbb{R}$,
$d_{\mathrm{GH}}(A \times_{\ell^1} (t_1 X), A \times_{\ell^1} (t_2 X)) =
\frac{|t_1 - t_2|}{2}\mathrm{diam}\,X$. -/
theorem realizationEGHDist_prodL1_separationQuotient_scaledMetric_eq {X : Type u} [MetricSpace X]
    [BoundedSpace X] {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) (t₁ t₂ : ℝ≥0) :
    Metric.realizationEGHDist (Metric.ProdL1 A (SeparationQuotient (Metric.ScaledMetric t₁ X)))
        (Metric.ProdL1 A (SeparationQuotient (Metric.ScaledMetric t₂ X))) =
      ENNReal.ofReal (|(t₁ : ℝ) - (t₂ : ℝ)| * Metric.diam (Set.univ : Set X) / 2) := by
  have : Nonempty A := (nonempty_of_not_isBounded_real hA).to_subtype
  have hAA : InSameCloud A A := by simp
  refine le_antisymm ?_ ?_
  · calc
      Metric.realizationEGHDist (Metric.ProdL1 A (SeparationQuotient (Metric.ScaledMetric t₁ X)))
          (Metric.ProdL1 A (SeparationQuotient (Metric.ScaledMetric t₂ X)))
        ≤ Metric.realizationEGHDist A A +
            Metric.realizationEGHDist (SeparationQuotient (Metric.ScaledMetric t₁ X))
              (SeparationQuotient (Metric.ScaledMetric t₂ X)) :=
          realizationEGHDist_prodL1_le
      _ = ENNReal.ofReal (|(t₁ : ℝ) - (t₂ : ℝ)| * Metric.diam (Set.univ : Set X) / 2) := by
          rw [Metric.realizationEGHDist_self, zero_add,
            realizationEGHDist_separationQuotient_scaledMetric_self]
  · rcases le_total (t₂ : ℝ) (t₁ : ℝ) with h | h
    · have hdiam :
          (Metric.diam (Set.univ : Set (SeparationQuotient (Metric.ScaledMetric t₁ X))) -
            Metric.diam (Set.univ : Set (SeparationQuotient (Metric.ScaledMetric t₂ X)))) / 2 =
          |(t₁ : ℝ) - (t₂ : ℝ)| * Metric.diam (Set.univ : Set X) / 2 := by
        rw [Metric.diam_univ_separationQuotient, Metric.diam_univ_separationQuotient,
          Metric.ScaledMetric.diam_univ, Metric.ScaledMetric.diam_univ, ← sub_mul,
          abs_of_nonneg (sub_nonneg.mpr h)]
      rw [← hdiam]
      exact realizationEGHDist_prodL1_ge_diam_sub_div_two hA hAA A
    · have hdiam :
          (Metric.diam (Set.univ : Set (SeparationQuotient (Metric.ScaledMetric t₂ X))) -
            Metric.diam (Set.univ : Set (SeparationQuotient (Metric.ScaledMetric t₁ X)))) / 2 =
          |(t₁ : ℝ) - (t₂ : ℝ)| * Metric.diam (Set.univ : Set X) / 2 := by
        rw [Metric.diam_univ_separationQuotient, Metric.diam_univ_separationQuotient,
          Metric.ScaledMetric.diam_univ, Metric.ScaledMetric.diam_univ, ← sub_mul,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      rw [← hdiam, Metric.realizationEGHDist_comm]
      exact realizationEGHDist_prodL1_ge_diam_sub_div_two hA hAA A

/-- Universe-lifting isometric equivalence `ULift.{u} ℝ ≃ᵢ ℝ`. -/
def uliftRealIsometryEquiv : ULift.{u} ℝ ≃ᵢ ℝ :=
  ⟨Equiv.ulift, Isometry.of_dist_eq fun _ _ ↦ rfl⟩

/-- For $t > 0$, $t(\mathrm{ULift}\,\mathbb{R} \times_{\ell^1} X)$ is isometric to
$\mathbb{R} \times_{\ell^1} (t X)$ via $(r, x) \mapsto (t r, x)$. -/
def scaledProdL1RealIsometryEquiv (X : Type u) [MetricSpace X] (t : ℝ≥0) (ht : t ≠ 0) :
    Metric.ScaledMetric t (Metric.ProdL1 (ULift.{u} ℝ) X) ≃ᵢ
      Metric.ProdL1 ℝ (Metric.ScaledMetric t X) where
  toFun p := ⟨(t : ℝ) * p.val.fst.down, ⟨p.val.snd⟩⟩
  invFun q := ⟨⟨ULift.up.{u} ((t : ℝ)⁻¹ * q.fst), q.snd.val⟩⟩
  left_inv p := by
    have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ht
    ext <;> simp [inv_mul_cancel_left₀ ht']
  right_inv q := by
    have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ht
    ext <;> simp [mul_inv_cancel_left₀ ht']
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    rw [Metric.ScaledMetric.dist_eq, Metric.ProdL1.dist_eq, Metric.ProdL1.dist_eq,
      Metric.ScaledMetric.dist_eq, ULift.dist_eq, mul_add]
    dsimp only
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg t.coe_nonneg]

/-- For $t > 0$ and a bounded nonempty metric space $X$,
$t(\mathrm{ULift}\,\mathbb{R} \times_{\ell^1} X)$ lies at finite Gromov–Hausdorff distance from
$\mathrm{ULift}\,\mathbb{R}$. -/
theorem correspondenceEGHDist_scaledProdL1Real_real_lt_top (X : Type u) [MetricSpace X]
    [Nonempty X] [BoundedSpace X] (t : ℝ≥0) [NeZero t] :
    Metric.correspondenceEGHDist (Metric.ScaledMetric t (Metric.ProdL1 (ULift.{u} ℝ) X))
      (ULift.{u} ℝ) < ⊤ := by
  have hzeroL : Metric.correspondenceEGHDist
      (Metric.ProdL1 ℝ (Metric.ScaledMetric t X)) (Metric.RealL1Scaled X t) = 0 := by
    rw [Metric.correspondenceEGHDist_comm]
    exact Metric.correspondenceEGHDist_realL1Scaled_prodL1 X t
  have hzeroR : Metric.correspondenceEGHDist ℝ (Metric.RealL1Scaled X 0) = 0 := by
    rw [Metric.correspondenceEGHDist_comm]
    exact Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv
      (Metric.realL1ScaledZeroIsometryEquiv X)
  rw [Metric.correspondenceEGHDist_isometryEquiv_left
      (scaledProdL1RealIsometryEquiv X t (NeZero.ne t)),
    Metric.correspondenceEGHDist_isometryEquiv_right uliftRealIsometryEquiv,
    Metric.correspondenceEGHDist_eq_of_zero_left hzeroL,
    Metric.correspondenceEGHDist_eq_of_zero_right hzeroR,
    Metric.correspondenceEGHDist_realL1Scaled]
  exact ENNReal.ofReal_lt_top

/-- Nonemptiness of `Metric.ScaledMetric t (Metric.ProdL1 (ULift.{u} ℝ) X)`. -/
theorem nonempty_scaledProdL1Real (X : Type u) [Nonempty X] (t : ℝ≥0) :
    Nonempty (Metric.ScaledMetric t (Metric.ProdL1 (ULift.{u} ℝ) X)) :=
  ⟨⟨⟨ULift.up.{u} 0, Classical.arbitrary X⟩⟩⟩

/-- The curve $\{\mathbb{R}\} \cup \{t(\mathbb{R} \times_{\ell^1} X) : t \in (0, +\infty)\}$ in
the cloud $[\mathbb{R}]$ (`Metric.GHCloud (ULift.{u} ℝ)`), returning $[\mathbb{R}]$ at $t \le 0$
and $[t(\mathbb{R} \times_{\ell^1} X)]$ for $t > 0$. -/
def realL1RayCurve (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X] (t : ℝ) :
    Metric.GHCloud (ULift.{u} ℝ) :=
  if ht : 0 < t then
    have : NeZero t.toNNReal := ⟨fun h ↦ ht.not_ge (Real.toNNReal_eq_zero.mp h)⟩
    have : Nonempty (Metric.ScaledMetric t.toNNReal (Metric.ProdL1 (ULift.{u} ℝ) X)) :=
      nonempty_scaledProdL1Real X t.toNNReal
    Metric.GHCloud.mkOfFinite (Metric.ScaledMetric t.toNNReal (Metric.ProdL1 (ULift.{u} ℝ) X))
      (correspondenceEGHDist_scaledProdL1Real_real_lt_top X t.toNNReal)
  else
    Metric.GHCloud.basepoint

/-- At $t = 0$, `realL1RayCurve X 0 = Metric.GHCloud.basepoint` ($= [\mathbb{R}]$). -/
@[simp]
theorem realL1RayCurve_zero (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X] :
    realL1RayCurve X 0 = Metric.GHCloud.basepoint := by
  dsimp only [realL1RayCurve]
  simp

/-- For $t > 0$, `realL1RayCurve X t` equals $[t(\mathbb{R} \times_{\ell^1} X)]$. -/
theorem realL1RayCurve_of_pos (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X]
    {t : ℝ} (ht : 0 < t) :
    have : NeZero t.toNNReal := ⟨fun h ↦ ht.not_ge (Real.toNNReal_eq_zero.mp h)⟩
    have : Nonempty (Metric.ScaledMetric t.toNNReal (Metric.ProdL1 (ULift.{u} ℝ) X)) :=
      nonempty_scaledProdL1Real X t.toNNReal
    realL1RayCurve X t =
      Metric.GHCloud.mkOfFinite (Metric.ScaledMetric t.toNNReal (Metric.ProdL1 (ULift.{u} ℝ) X))
        (correspondenceEGHDist_scaledProdL1Real_real_lt_top X t.toNNReal) := by
  dsimp only [realL1RayCurve]
  simp [ht]

/-- For all $t \ge 0$, `realL1RayCurve X t` coincides in `Metric.GHCloud (ULift.{u} ℝ)` with
$[\mathbb{R} \times_{\ell^1} (tX)]$. -/
theorem realL1RayCurve_eq_realL1Scaled (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X]
    {t : ℝ} (ht : 0 ≤ t) :
    realL1RayCurve X t =
      Metric.GHCloud.mkOfFinite (Metric.RealL1Scaled X t.toNNReal)
        (by
          have hzero : Metric.correspondenceEGHDist ℝ (Metric.RealL1Scaled X 0) = 0 := by
            rw [Metric.correspondenceEGHDist_comm]
            exact Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv
              (Metric.realL1ScaledZeroIsometryEquiv X)
          rw [Metric.correspondenceEGHDist_isometryEquiv_right uliftRealIsometryEquiv,
            Metric.correspondenceEGHDist_eq_of_zero_right hzero,
            Metric.correspondenceEGHDist_realL1Scaled]
          exact ENNReal.ofReal_lt_top) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [realL1RayCurve_zero, Metric.GHCloud.basepoint_def, Metric.GHCloud.mkOfFinite_eq_iff,
      Metric.correspondenceEGHDist_isometryEquiv_left uliftRealIsometryEquiv,
      Metric.correspondenceEGHDist_comm]
    rw [Real.toNNReal_zero]
    exact Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv
      (Metric.realL1ScaledZeroIsometryEquiv X)
  · have : NeZero t.toNNReal := ⟨fun h ↦ ht_pos.not_ge (Real.toNNReal_eq_zero.mp h)⟩
    have : Nonempty (Metric.ScaledMetric t.toNNReal (Metric.ProdL1 (ULift.{u} ℝ) X)) :=
      nonempty_scaledProdL1Real X t.toNNReal
    rw [realL1RayCurve_of_pos X ht_pos, Metric.GHCloud.mkOfFinite_eq_iff,
      Metric.correspondenceEGHDist_isometryEquiv_left
        (scaledProdL1RealIsometryEquiv X t.toNNReal (NeZero.ne t.toNNReal)),
      Metric.correspondenceEGHDist_comm, Metric.correspondenceEGHDist_realL1Scaled_prodL1]

/-- Exact Gromov–Hausdorff distance along `realL1RayCurve X` for $t_1, t_2 \ge 0$:
$d_{\mathrm{GH}}(\gamma(t_1), \gamma(t_2)) = \frac{|t_1 - t_2|}{2}\mathrm{diam}\,X$. -/
theorem dist_realL1RayCurve (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X]
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    dist (realL1RayCurve X t₁) (realL1RayCurve X t₂) =
      |t₁ - t₂| * Metric.diam (Set.univ : Set X) / 2 := by
  rw [realL1RayCurve_eq_realL1Scaled X ht₁, realL1RayCurve_eq_realL1Scaled X ht₂,
    Metric.GHCloud.dist_mkOfFinite, Metric.correspondenceEGHDist_realL1Scaled,
    ENNReal.toReal_ofReal (by positivity), Real.coe_toNNReal _ ht₁, Real.coe_toNNReal _ ht₂]

/-- Corollary 3: for any bounded nonempty metric space $X$ and any $0 \le a \le b$, the affine
reparametrization of `realL1RayCurve X` on $[a, b]$ is a geodesic segment in
`Metric.GHCloud (ULift.{u} ℝ)`. -/
theorem isGeodesicSegment_realL1RayCurve (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    TauCeti.IsGeodesicSegment (fun s : ℝ ↦ realL1RayCurve X ((1 - s) * a + s * b))
      (realL1RayCurve X a) (realL1RayCurve X b) where
  source := by simp
  target := by simp
  dist_eq s hs t ht := by
    have hs_nn : 0 ≤ (1 - s) * a + s * b :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ha) (mul_nonneg hs.1 (ha.trans hab))
    have ht_nn : 0 ≤ (1 - t) * a + t * b :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 (ha.trans hab))
    rw [dist_realL1RayCurve X hs_nn ht_nn, dist_realL1RayCurve X ha (ha.trans hab),
      show ((1 - s) * a + s * b) - ((1 - t) * a + t * b) = (s - t) * (b - a) by ring,
      abs_mul, abs_sub_comm b a]
    ring

/-- Corollary 3 (unit-speed geodesic ray): when $\mathrm{diam}\,X > 0$, reparametrizing
`realL1RayCurve X` by $s \mapsto \frac{2 s}{\mathrm{diam}\,X}$ yields an isometric embedding of
$\mathbb{R}_{\ge 0}$ into `Metric.GHCloud (ULift.{u} ℝ)`. -/
theorem isometry_realL1RayCurve_unitSpeed (X : Type u) [MetricSpace X] [Nonempty X]
    [BoundedSpace X] (hdiam : 0 < Metric.diam (Set.univ : Set X)) :
    Isometry (fun s : ℝ≥0 ↦ realL1RayCurve X (2 * (s : ℝ) / Metric.diam (Set.univ : Set X))) := by
  refine Isometry.of_dist_eq fun s₁ s₂ ↦ ?_
  have hs₁ : 0 ≤ 2 * (s₁ : ℝ) / Metric.diam (Set.univ : Set X) := by positivity [s₁.coe_nonneg]
  have hs₂ : 0 ≤ 2 * (s₂ : ℝ) / Metric.diam (Set.univ : Set X) := by positivity [s₂.coe_nonneg]
  rw [dist_realL1RayCurve X hs₁ hs₂, NNReal.dist_eq,
    show 2 * (s₁ : ℝ) / Metric.diam (Set.univ : Set X) -
      2 * (s₂ : ℝ) / Metric.diam (Set.univ : Set X) =
      2 * ((s₁ : ℝ) - (s₂ : ℝ)) / Metric.diam (Set.univ : Set X) by ring,
    abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hdiam,
    div_mul_cancel₀ _ hdiam.ne', mul_div_cancel_left₀ _ two_ne_zero]

/-- Universe-lifting isometric equivalence `ULift.{u} A ≃ᵢ A` for a subset `A : Set ℝ`. -/
def uliftSetRealIsometryEquiv (A : Set ℝ) : ULift.{u} A ≃ᵢ A :=
  ⟨Equiv.ulift, Isometry.of_dist_eq fun _ _ ↦ rfl⟩

/-- For a bounded nonempty metric space $X$ and a subset $A \subset \mathbb{R}$,
$\mathrm{ULift}\,A \times_{\ell^1} (tX)$ lies at finite Gromov–Hausdorff distance from
$\mathrm{ULift}\,A$. -/
theorem correspondenceEGHDist_prodL1_sepQuot_lt_top (X : Type u) [MetricSpace X] [Nonempty X]
    [BoundedSpace X] (A : Set ℝ) (t : ℝ≥0) :
    Metric.correspondenceEGHDist
      (Metric.ProdL1 (ULift.{u} A) (SeparationQuotient (Metric.ScaledMetric t X)))
      (ULift.{u} A) < ⊤ := by
  have eA : Metric.ProdL1 (ULift.{u} A) PUnit.{u + 1} ≃ᵢ ULift.{u} A :=
    ⟨⟨fun p ↦ p.fst, fun a ↦ ⟨a, PUnit.unit⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Isometry.of_dist_eq fun _ _ ↦ by simp⟩
  have hAP : Metric.correspondenceEGHDist (Metric.ProdL1 (ULift.{u} A) PUnit.{u + 1})
      (ULift.{u} A) = 0 :=
    Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv eA
  have hXP : Metric.correspondenceEGHDist (SeparationQuotient (Metric.ScaledMetric t X))
      PUnit.{u + 1} < ⊤ := by
    rw [Metric.correspondenceEGHDist_punit_lt_top_iff]
    infer_instance
  refine (Metric.correspondenceEGHDist_triangle _
    (Metric.ProdL1 (ULift.{u} A) PUnit.{u + 1}) (ULift.{u} A)).trans_lt ?_
  rw [hAP, add_zero, ← Metric.realizationEGHDist_eq_correspondenceEGHDist]
  exact realizationEGHDist_prodL1_le.trans_lt
    (ENNReal.add_lt_top.mpr
      ⟨by simp, by simpa [Metric.realizationEGHDist_eq_correspondenceEGHDist] using hXP⟩)

/-- For an arbitrary unbounded subset $A \subset \mathbb{R}$ and a bounded nonempty metric space
$X$, the curve $t \mapsto [A \times_{\ell^1} (tX)]$ in `Metric.GHCloud (ULift.{u} A)`
(Abstract/Introduction). -/
def genL1RayCurve {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) (X : Type u) [MetricSpace X]
    [Nonempty X] [BoundedSpace X] (t : ℝ) : Metric.GHCloud (ULift.{u} A) :=
  have : Nonempty A := (nonempty_of_not_isBounded_real hA).to_subtype
  Metric.GHCloud.mkOfFinite
    (Metric.ProdL1 (ULift.{u} A) (SeparationQuotient (Metric.ScaledMetric t.toNNReal X)))
    (correspondenceEGHDist_prodL1_sepQuot_lt_top X A t.toNNReal)

/-- Exact distance along `genL1RayCurve hA X` for $t_1, t_2 \ge 0$:
$d_{\mathrm{GH}}(A \times_{\ell^1} (t_1 X), A \times_{\ell^1} (t_2 X)) =
\frac{|t_1 - t_2|}{2}\mathrm{diam}\,X$. -/
theorem dist_genL1RayCurve {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) (X : Type u) [MetricSpace X]
    [Nonempty X] [BoundedSpace X] {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    dist (genL1RayCurve hA X t₁) (genL1RayCurve hA X t₂) =
      |t₁ - t₂| * Metric.diam (Set.univ : Set X) / 2 := by
  have : Nonempty A := (nonempty_of_not_isBounded_real hA).to_subtype
  dsimp only [genL1RayCurve]
  rw [Metric.GHCloud.dist_mkOfFinite,
    Metric.correspondenceEGHDist_isometryEquiv_left
      (Metric.ProdL1.isometryEquivOfIsometryEquiv (uliftSetRealIsometryEquiv.{u} A)
        (IsometryEquiv.refl _)),
    Metric.correspondenceEGHDist_isometryEquiv_right
      (Metric.ProdL1.isometryEquivOfIsometryEquiv (uliftSetRealIsometryEquiv.{u} A)
        (IsometryEquiv.refl _)),
    ← Metric.realizationEGHDist_eq_correspondenceEGHDist,
    realizationEGHDist_prodL1_separationQuotient_scaledMetric_eq hA t₁.toNNReal t₂.toNNReal,
    ENNReal.toReal_ofReal (by positivity), Real.coe_toNNReal _ ht₁, Real.coe_toNNReal _ ht₂]

/-- For an arbitrary unbounded subset $A \subset \mathbb{R}$ and bounded nonempty $X$, every
compact subinterval $[a, b] \subseteq [0, \infty)$ of `genL1RayCurve hA X` is a geodesic segment in
`Metric.GHCloud (ULift.{u} A)`. -/
theorem isGeodesicSegment_genL1RayCurve {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) (X : Type u)
    [MetricSpace X] [Nonempty X] [BoundedSpace X] {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    TauCeti.IsGeodesicSegment (fun s : ℝ ↦ genL1RayCurve hA X ((1 - s) * a + s * b))
      (genL1RayCurve hA X a) (genL1RayCurve hA X b) where
  source := by simp
  target := by simp
  dist_eq s hs t ht := by
    have hs_nn : 0 ≤ (1 - s) * a + s * b :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ha) (mul_nonneg hs.1 (ha.trans hab))
    have ht_nn : 0 ≤ (1 - t) * a + t * b :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 (ha.trans hab))
    rw [dist_genL1RayCurve hA X hs_nn ht_nn, dist_genL1RayCurve hA X ha (ha.trans hab),
      show ((1 - s) * a + s * b) - ((1 - t) * a + t * b) = (s - t) * (b - a) by ring,
      abs_mul, abs_sub_comm b a]
    ring

end GeodesicLinesInCloud

section Example1ShiftAndRepair

/-- Metric space $M + c$ obtained from $(M, d_M)$ by adding a constant $c \in \mathbb{R}_{\ge 0}$
to the distance between every pair of distinct points (Example 1). -/
@[ext]
structure MetricShift (M : Type*) (c : ℝ≥0) where
  /-- Underlying point in `M`. -/
  val : M

namespace MetricShift

/-- `MetricShift M c` inherits nonemptiness from `M`. -/
instance instNonempty {M : Type*} {c : ℝ≥0} [Nonempty M] : Nonempty (MetricShift M c) :=
  ⟨⟨Classical.arbitrary M⟩⟩

/-- `MetricShift M c` inherits `Inhabited` from `M`. -/
instance instInhabited {M : Type*} {c : ℝ≥0} [Inhabited M] : Inhabited (MetricShift M c) :=
  ⟨⟨default⟩⟩

/-- Metric space structure on `MetricShift M c` with $d(x, y) = d_M(x, y) + c$ for $x \ne y$. -/
instance instMetricSpace {M : Type*} [MetricSpace M] (c : ℝ≥0) :
    MetricSpace (MetricShift M c) := by
  classical
  exact
    { dist x y := if x = y then 0 else dist x.val y.val + (c : ℝ)
      dist_self x := by simp
      dist_comm x y := by
        by_cases h : x = y
        · subst h; simp
        · have hyx : y ≠ x := Ne.symm h
          simp [h, hyx, dist_comm]
      dist_triangle x y z := by
        by_cases hxz : x = z
        · subst hxz
          by_cases hxy : x = y
          · subst hxy; simp
          · have hyx : y ≠ x := Ne.symm hxy
            simp [hxy, hyx]
            linarith [dist_nonneg (x := x.val) (y := y.val),
              dist_nonneg (x := y.val) (y := x.val), c.coe_nonneg]
        · by_cases hxy : x = y
          · subst hxy; simp [hxz]
          · by_cases hyz : y = z
            · subst hyz; simp [hxy]
            · simp only [hxz, hxy, hyz, ↓reduceIte]
              linarith [dist_triangle x.val y.val z.val, c.coe_nonneg]
      eq_of_dist_eq_zero {x y} h := by
        by_contra hne
        simp only [hne, ↓reduceIte] at h
        rcases eq_or_lt_of_le c.coe_nonneg with hc0 | hc_pos
        · rw [← hc0, add_zero] at h
          have hval : x.val = y.val := @eq_of_dist_eq_zero M _ x.val y.val h
          exact hne (MetricShift.ext hval)
        · linarith [dist_nonneg (x := x.val) (y := y.val)] }

/-- Distance formula on `MetricShift M c` when $x = y$. -/
theorem dist_of_eq {M : Type*} [MetricSpace M] {c : ℝ≥0} {x y : MetricShift M c} (h : x = y) :
    dist x y = 0 := by
  subst h
  exact dist_self x

/-- Distance formula on `MetricShift M c` when $x \ne y$. -/
theorem dist_of_ne {M : Type*} [MetricSpace M] {c : ℝ≥0} {x y : MetricShift M c} (h : x ≠ y) :
    dist x y = dist x.val y.val + (c : ℝ) := by
  classical
  change (if x = y then 0 else dist x.val y.val + (c : ℝ)) = _
  simp [h]

/-- `MetricShift M c` is bounded whenever `M` is bounded. -/
instance instBoundedSpace {M : Type*} [MetricSpace M] [BoundedSpace M] (c : ℝ≥0) :
    BoundedSpace (MetricShift M c) where
  bounded_univ := by
    obtain ⟨C, hC⟩ := isBounded_iff.mp (BoundedSpace.bounded_univ (α := M))
    refine isBounded_iff.mpr ⟨max C 0 + (c : ℝ), fun x _ y _ ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy
      rw [dist_self]
      positivity [c.coe_nonneg]
    · rw [dist_of_ne hxy]
      linarith [hC (Set.mem_univ x.val) (Set.mem_univ y.val), le_max_left C 0]

/-- `MetricShift M c` lies at Gromov–Hausdorff distance at most $c / 2$ from $M$. -/
theorem realizationEGHDist_le (M : Type u) [MetricSpace M] (c : ℝ≥0) :
    Metric.realizationEGHDist (MetricShift M c) M ≤ ENNReal.ofReal ((c : ℝ) / 2) := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist, Metric.correspondenceEGHDist_def,
    ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  refine ENNReal.div_le_div_right ?_ 2
  refine iInf₂_le_of_le {p : MetricShift M c × M | p.1.val = p.2}
    ⟨fun x ↦ ⟨x.val, rfl⟩, fun y ↦ ⟨⟨y⟩, rfl⟩⟩ (Metric.edistortion_le_iff.mpr ?_)
  rintro ⟨⟨x₁⟩, y₁⟩ (rfl : x₁ = y₁) ⟨⟨x₂⟩, y₂⟩ (rfl : x₂ = y₂)
  rw [edist_dist, Real.dist_eq]
  by_cases h : (⟨x₁⟩ : MetricShift M c) = ⟨x₂⟩
  · have hval : x₁ = x₂ := congrArg MetricShift.val h
    subst hval
    simp
  · rw [dist_of_ne h,
      show dist x₁ x₂ + (c : ℝ) - dist x₁ x₂ = (c : ℝ) by ring, abs_of_nonneg c.coe_nonneg]

/-- Diameter of `MetricShift (Set.Icc (0 : ℝ) 1) c` equals $1 + c$. -/
theorem diam_univ_Icc (c : ℝ≥0) :
    Metric.diam (Set.univ : Set (MetricShift (Set.Icc (0 : ℝ) 1) c)) = 1 + (c : ℝ) := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity [c.coe_nonneg])
    fun x _ y _ ↦ ?_) ?_
  · by_cases hxy : x = y
    · subst hxy
      rw [dist_self]
      positivity [c.coe_nonneg]
    · rw [dist_of_ne hxy]
      have hval : dist x.val y.val ≤ 1 := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_le]
        exact ⟨by linarith [x.val.2.1, y.val.2.2], by linarith [x.val.2.2, y.val.2.1]⟩
      linarith
  · let p₀ : MetricShift (Set.Icc (0 : ℝ) 1) c := ⟨⟨0, by norm_num⟩⟩
    let p₁ : MetricShift (Set.Icc (0 : ℝ) 1) c := ⟨⟨1, by norm_num⟩⟩
    have hne : p₀ ≠ p₁ := fun h ↦ by
      have : (0 : ℝ) = 1 := congrArg (fun q ↦ (q.val : ℝ)) h
      norm_num at this
    have hd : dist p₀ p₁ = 1 + (c : ℝ) := by
      rw [dist_of_ne hne]
      simp [p₀, p₁, Subtype.dist_eq, Real.dist_eq]
    rw [← hd]
    exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial

end MetricShift

/-- Counterexample to the specific isometry claim in Example 1 (`main.tex`, line 450): for any
$c > 0$, the identity bijection between $P = (\mathbb{R} + c) \times_{\ell^1} [0, 1]$ and
$Q = \mathbb{R} \times_{\ell^1} ([0, 1] + c)$ is not an isometry. -/
theorem not_isometry_id_example1 (c : ℝ≥0) (hc : 0 < c) :
    ¬ Isometry (fun p : Metric.ProdL1 (MetricShift ℝ c) (Set.Icc (0 : ℝ) 1) ↦
      (⟨p.fst.val, ⟨p.snd⟩⟩ : Metric.ProdL1 ℝ (MetricShift (Set.Icc (0 : ℝ) 1) c))) := by
  intro hiso
  let p₀ : Metric.ProdL1 (MetricShift ℝ c) (Set.Icc (0 : ℝ) 1) := ⟨⟨0⟩, ⟨0, by norm_num⟩⟩
  let p₁ : Metric.ProdL1 (MetricShift ℝ c) (Set.Icc (0 : ℝ) 1) := ⟨⟨0⟩, ⟨1, by norm_num⟩⟩
  have hdist := hiso.dist_eq p₀ p₁
  have hne : (⟨(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)⟩ : MetricShift (Set.Icc (0 : ℝ) 1) c) ≠
      ⟨⟨1, by norm_num⟩⟩ := fun h ↦ by
    have : (0 : ℝ) = 1 := congrArg (fun q ↦ (q.val : ℝ)) h
    norm_num at this
  have h1 : dist p₀ p₁ = 1 := by
    simp [p₀, p₁, Metric.ProdL1.dist_eq, Subtype.dist_eq, Real.dist_eq]
  have h2 : dist (⟨p₀.fst.val, ⟨p₀.snd⟩⟩ : Metric.ProdL1 ℝ (MetricShift (Set.Icc (0 : ℝ) 1) c))
      ⟨p₁.fst.val, ⟨p₁.snd⟩⟩ = 1 + (c : ℝ) := by
    rw [Metric.ProdL1.dist_eq]
    dsimp only [p₀, p₁]
    rw [dist_self, zero_add, MetricShift.dist_of_ne hne, Subtype.dist_eq, Real.dist_eq]
    norm_num
  rw [h1, h2] at hdist
  linarith [NNReal.coe_pos.mpr hc]

private lemma chain_fst_eq_of_dist_lt {c : ℝ≥0}
    (u : ℕ → Metric.ProdL1 (MetricShift ℝ c) (Set.Icc (0 : ℝ) 1))
    (hstep : ∀ k : ℕ, dist (u k) (u (k + 1)) < (c : ℝ)) :
    ∀ k : ℕ, (u k).fst = (u 0).fst := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [← ih]
      by_contra hne
      have h1 : (c : ℝ) ≤ dist (u k).fst (u (k + 1)).fst := by
        rw [MetricShift.dist_of_ne (Ne.symm hne)]
        linarith [dist_nonneg (x := (u k).fst.val) (y := (u (k + 1)).fst.val)]
      have h2 := hstep k
      rw [Metric.ProdL1.dist_eq] at h2
      linarith [dist_nonneg (x := (u k).snd) (y := (u (k + 1)).snd)]

/-- Counterexample strengthening for Example 1: for any $c > 0$, there is no isometric equivalence
at all between $P = (\mathbb{R} + c) \times_{\ell^1} [0, 1]$ and
$Q = \mathbb{R} \times_{\ell^1} ([0, 1] + c)$. -/
theorem isEmpty_isometryEquiv_example1 (c : ℝ≥0) (hc : 0 < c) :
    IsEmpty (Metric.ProdL1 (MetricShift ℝ c) (Set.Icc (0 : ℝ) 1) ≃ᵢ
      Metric.ProdL1 ℝ (MetricShift (Set.Icc (0 : ℝ) 1) c)) := by
  refine ⟨fun e ↦ ?_⟩
  have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr hc
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / (c : ℝ))
  let N : ℕ := M + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep_lt : 2 / (N : ℝ) < (c : ℝ) := by
    rw [div_lt_iff₀ hN_pos]
    have h1 := (div_lt_iff₀ hc_pos).mp hM
    have h2 : (M : ℝ) < (N : ℝ) := by dsimp only [N]; push_cast; linarith
    nlinarith
  let y₀ : MetricShift (Set.Icc (0 : ℝ) 1) c := ⟨⟨0, by norm_num⟩⟩
  let q : ℕ → Metric.ProdL1 ℝ (MetricShift (Set.Icc (0 : ℝ) 1) c) :=
    fun k ↦ ⟨2 * (k : ℝ) / (N : ℝ), y₀⟩
  have hq_step : ∀ k : ℕ, dist (q k) (q (k + 1)) < (c : ℝ) := by
    intro k
    rw [Metric.ProdL1.dist_eq, dist_self, add_zero, Real.dist_eq]
    have hdiff : 2 * (k : ℝ) / (N : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) / (N : ℝ) = -(2 / (N : ℝ)) := by
      push_cast; ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity)]
    exact hstep_lt
  have hfst := chain_fst_eq_of_dist_lt (fun k ↦ e.symm (q k))
    (fun k ↦ by simpa [e.symm.dist_eq] using hq_step k) N
  have hdist_N : dist (q 0) (q N) = 2 := by
    rw [Metric.ProdL1.dist_eq, dist_self, add_zero, Real.dist_eq]
    dsimp only [q]
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_sub, abs_neg]
    rw [mul_div_cancel_right₀ _ hN_pos.ne', abs_of_pos zero_lt_two]
  have hdist_P : dist (e.symm (q 0)) (e.symm (q N)) ≤ 1 := by
    rw [Metric.ProdL1.dist_eq, hfst, dist_self, zero_add, Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [(e.symm (q 0)).snd.2.1, (e.symm (q N)).snd.2.2],
      by linarith [(e.symm (q 0)).snd.2.2, (e.symm (q N)).snd.2.1]⟩
  rw [← e.symm.dist_eq] at hdist_N
  linarith

/-- Exact Gromov–Hausdorff distance for the spaces $P = (\mathbb{R} + c) \times_{\ell^1} [0, 1]$
and $Q = \mathbb{R} \times_{\ell^1} ([0, 1] + c)$ of Example 1: $d_{\mathrm{GH}}(P, Q) = c / 2$,
matching $|\mathrm{diam}([0, 1]) - \mathrm{diam}([0, 1] + c)| / 2$ rather than violating it. -/
theorem realizationEGHDist_example1_eq (c : ℝ≥0) :
    Metric.realizationEGHDist (Metric.ProdL1 (MetricShift ℝ c) (Set.Icc (0 : ℝ) 1))
        (Metric.ProdL1 ℝ (MetricShift (Set.Icc (0 : ℝ) 1) c)) =
      ENNReal.ofReal ((c : ℝ) / 2) := by
  let P := Metric.ProdL1 (MetricShift ℝ c) (Set.Icc (0 : ℝ) 1)
  let Q := Metric.ProdL1 ℝ (MetricShift (Set.Icc (0 : ℝ) 1) c)
  refine le_antisymm ?_ ?_
  · let R : Set (P × Q) := {p | p.1.fst.val = p.2.fst ∧ p.1.snd = p.2.snd.val}
    have hRc : Metric.IsCorrespondence R :=
      ⟨fun ⟨⟨r⟩, x⟩ ↦ ⟨⟨r, ⟨x⟩⟩, rfl, rfl⟩, fun ⟨r, ⟨x⟩⟩ ↦ ⟨⟨⟨r⟩, x⟩, rfl, rfl⟩⟩
    have hRed : Metric.edistortion R ≤ ENNReal.ofReal (c : ℝ) := by
      rw [Metric.edistortion_le_iff]
      rintro ⟨⟨⟨r₁⟩, x₁⟩, ⟨r₁', ⟨x₁'⟩⟩⟩ ⟨h1, h2⟩ ⟨⟨⟨r₂⟩, x₂⟩, ⟨r₂', ⟨x₂'⟩⟩⟩ ⟨h3, h4⟩
      dsimp only at h1 h2 h3 h4
      subst h1 h2 h3 h4
      rw [edist_dist, Real.dist_eq, Metric.ProdL1.dist_eq, Metric.ProdL1.dist_eq]
      by_cases hr : (⟨r₁⟩ : MetricShift ℝ c) = ⟨r₂⟩
      · have hr' : r₁ = r₂ := congrArg MetricShift.val hr
        subst hr'
        by_cases hx : (⟨x₁⟩ : MetricShift (Set.Icc (0 : ℝ) 1) c) = ⟨x₂⟩
        · have hx' : x₁ = x₂ := congrArg MetricShift.val hx
          subst hx'
          simp
        · dsimp only
          rw [MetricShift.dist_of_eq rfl, MetricShift.dist_of_ne hx, dist_self, zero_add, zero_add]
          dsimp only
          rw [show dist x₁ x₂ - (dist x₁ x₂ + (c : ℝ)) = -(c : ℝ) by ring, abs_neg,
            abs_of_nonneg c.coe_nonneg]
      · by_cases hx : (⟨x₁⟩ : MetricShift (Set.Icc (0 : ℝ) 1) c) = ⟨x₂⟩
        · have hx' : x₁ = x₂ := congrArg MetricShift.val hx
          subst hx'
          dsimp only
          rw [MetricShift.dist_of_ne hr, MetricShift.dist_of_eq rfl, dist_self, add_zero, add_zero]
          dsimp only
          rw [show dist r₁ r₂ + (c : ℝ) - dist r₁ r₂ = (c : ℝ) by ring,
            abs_of_nonneg c.coe_nonneg]
        · dsimp only
          rw [MetricShift.dist_of_ne hr, MetricShift.dist_of_ne hx]
          dsimp only
          rw [show dist r₁ r₂ + (c : ℝ) + dist x₁ x₂ -
            (dist r₁ r₂ + (dist x₁ x₂ + (c : ℝ))) = 0 by ring, abs_zero, ENNReal.ofReal_zero]
          exact bot_le
    rw [Metric.realizationEGHDist_eq_correspondenceEGHDist, Metric.correspondenceEGHDist_def,
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    exact ENNReal.div_le_div_right (iInf₂_le_of_le R hRc hRed) 2
  · rw [Metric.realizationEGHDist_eq_correspondenceEGHDist, Metric.correspondenceEGHDist_def,
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    gcongr
    refine le_iInf₂ fun R hR ↦ ?_
    by_cases hRfin : Metric.edistortion R = ⊤
    · rw [hRfin]; exact le_top
    rw [← Metric.ofReal_distortion hRfin]
    refine ENNReal.ofReal_le_ofReal ?_
    set σ : ℝ := Metric.distortion R
    have hσ0 : 0 ≤ σ := Metric.distortion_nonneg R
    by_contra hlt
    push Not at hlt
    let L : ℝ := σ + 2
    have hL : 0 < L := by dsimp only [L]; linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (L / ((c : ℝ) - σ))
    let N : ℕ := M + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hstep_lt : L / (N : ℝ) < (c : ℝ) - σ := by
      rw [div_lt_iff₀ hN_pos]
      have h1 := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hM
      have h2 : (M : ℝ) < (N : ℝ) := by dsimp only [N]; push_cast; linarith
      nlinarith
    let y₀ : MetricShift (Set.Icc (0 : ℝ) 1) c := ⟨⟨0, by norm_num⟩⟩
    let q : ℕ → Q := fun k ↦ ⟨(k : ℝ) * (L / (N : ℝ)), y₀⟩
    let p : ℕ → P := fun k ↦ (hR.2 (q k)).choose
    have hpR : ∀ k : ℕ, (p k, q k) ∈ R := fun k ↦ (hR.2 (q k)).choose_spec
    have h0N_ne : (p 0).fst ≠ (p N).fst := by
      intro hfst
      have hp_le : dist (p 0) (p N) ≤ 1 := by
        rw [Metric.ProdL1.dist_eq, hfst, dist_self, zero_add, Subtype.dist_eq, Real.dist_eq,
          abs_le]
        exact ⟨by linarith [(p 0).snd.2.1, (p N).snd.2.2],
          by linarith [(p 0).snd.2.2, (p N).snd.2.1]⟩
      have hq_eq : dist (q 0) (q N) = L := by
        rw [Metric.ProdL1.dist_eq, dist_self, add_zero, Real.dist_eq]
        dsimp only [q]
        simp only [Nat.cast_zero, zero_mul, zero_sub, abs_neg]
        rw [mul_div_cancel₀ _ hN_pos.ne', abs_of_pos hL]
      have habs := abs_le.mp (Metric.abs_dist_sub_le_distortion hRfin (hpR 0) (hpR N))
      dsimp only [L] at hq_eq
      linarith
    have hex_jump : ∃ k < N, (p k).fst ≠ (p (k + 1)).fst := by
      by_contra hno
      push Not at hno
      have hall : ∀ m ≤ N, (p m).fst = (p 0).fst := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih => rw [← hno m (Nat.lt_of_succ_le hm), ih (Nat.le_of_succ_le hm)]
      exact h0N_ne (hall N le_rfl).symm
    obtain ⟨k, _, hk_ne⟩ := hex_jump
    have hp_ge : (c : ℝ) ≤ dist (p k) (p (k + 1)) := by
      rw [Metric.ProdL1.dist_eq, MetricShift.dist_of_ne hk_ne]
      linarith [dist_nonneg (x := (p k).fst.val) (y := (p (k + 1)).fst.val),
        dist_nonneg (x := (p k).snd) (y := (p (k + 1)).snd)]
    have hq_eq : dist (q k) (q (k + 1)) = L / (N : ℝ) := by
      rw [Metric.ProdL1.dist_eq, dist_self, add_zero, Real.dist_eq]
      have hdiff : (k : ℝ) * (L / (N : ℝ)) - ((k + 1 : ℕ) : ℝ) * (L / (N : ℝ)) =
          -(L / (N : ℝ)) := by
        push_cast; ring
      rw [hdiff, abs_neg, abs_of_pos (div_pos hL hN_pos)]
    have habs := abs_le.mp (Metric.abs_dist_sub_le_distortion hRfin (hpR k) (hpR (k + 1)))
    linarith

/-- Repaired Example 1: there exist spaces $A, B \in [\mathbb{R}]$ and $X, Y \in [\Delta_1]$
(namely $A = \mathbb{R} \times_{\ell^1} [0, 1]$, $X = \Delta_1$, $B = \mathbb{R}$, $Y = [0, 1]$)
such that $P = A \times_{\ell^1} X$ and $Q = B \times_{\ell^1} Y$ are isometric
($d_{\mathrm{GH}}(P, Q) = 0$), whereas $|\mathrm{diam}\,X - \mathrm{diam}\,Y| / 2 = 1 / 2 > 0$. -/
theorem exists_repaired_example1 :
    ∃ (A : Type) (_ : MetricSpace A) (_ : Nonempty A)
      (B : Type) (_ : MetricSpace B) (_ : Nonempty B)
      (X : Type) (_ : MetricSpace X) (_ : Nonempty X) (_ : BoundedSpace X)
      (Y : Type) (_ : MetricSpace Y) (_ : Nonempty Y) (_ : BoundedSpace Y),
      InSameCloud A ℝ ∧ InSameCloud B ℝ ∧
      Nonempty (Metric.ProdL1 A X ≃ᵢ Metric.ProdL1 B Y) ∧
      Metric.realizationEGHDist (Metric.ProdL1 A X) (Metric.ProdL1 B Y) = 0 ∧
      Metric.realizationEGHDist (Metric.ProdL1 A X) (Metric.ProdL1 B Y) <
        ENNReal.ofReal
          (|(Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)) / 2|) := by
  let A : Type := Metric.ProdL1 ℝ (Set.Icc (0 : ℝ) 1)
  let X : Type := PUnit.{1}
  let B : Type := ℝ
  let Y : Type := Set.Icc (0 : ℝ) 1
  have hY_bdd : BoundedSpace Y := Bornology.isBounded_univ.mp isBounded_of_compactSpace
  have hY_ne : Nonempty Y := ⟨⟨0, by norm_num⟩⟩
  have hA_cloud : InSameCloud A ℝ := by
    have hYP : Metric.realizationEGHDist Y PUnit.{1} < ⊤ := by
      rw [Metric.realizationEGHDist_eq_correspondenceEGHDist,
        Metric.correspondenceEGHDist_punit_lt_top_iff]
      exact hY_bdd
    have hRP : Metric.realizationEGHDist (Metric.ProdL1 ℝ PUnit.{1}) ℝ = 0 := by
      rw [Metric.realizationEGHDist_eq_correspondenceEGHDist]
      exact Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv
        Metric.ProdL1.realPUnitIsometryEquiv
    rw [inSameCloud_def]
    refine (Metric.realizationEGHDist_triangle A (Metric.ProdL1 ℝ PUnit.{1}) ℝ).trans_lt ?_
    rw [hRP, add_zero]
    exact realizationEGHDist_prodL1_le.trans_lt (ENNReal.add_lt_top.mpr ⟨by simp, hYP⟩)
  have hB_cloud : InSameCloud B ℝ := by
    dsimp only [B]
    simp
  let e : Metric.ProdL1 A X ≃ᵢ Metric.ProdL1 B Y :=
    ⟨⟨fun p ↦ p.fst, fun q ↦ ⟨q, PUnit.unit⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Isometry.of_dist_eq fun _ _ ↦ by
        rw [Metric.ProdL1.dist_eq, Metric.ProdL1.dist_eq, Metric.ProdL1.dist_eq, dist_self,
          add_zero]⟩
  have hdist0 : Metric.realizationEGHDist (Metric.ProdL1 A X) (Metric.ProdL1 B Y) = 0 := by
    rw [Metric.realizationEGHDist_eq_correspondenceEGHDist]
    exact Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv e
  have hdiamX : Metric.diam (Set.univ : Set X) = 0 :=
    le_antisymm
      (Metric.diam_le_of_forall_dist_le le_rfl fun x _ y _ ↦ by
        rw [Subsingleton.elim x y, dist_self])
      Metric.diam_nonneg
  have hdiamY : Metric.diam (Set.univ : Set Y) = 1 := by
    refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun u _ v _ ↦ ?_) ?_
    · rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [u.2.1, v.2.2], by linarith [u.2.2, v.2.1]⟩
    · calc
        (1 : ℝ) = dist (⟨0, by norm_num⟩ : Y) ⟨1, by norm_num⟩ := by
          rw [Subtype.dist_eq, Real.dist_eq]
          norm_num
        _ ≤ Metric.diam (Set.univ : Set Y) :=
          Metric.dist_le_diam_of_mem hY_bdd.bounded_univ trivial trivial
  refine ⟨A, inferInstance, inferInstance, B, inferInstance, inferInstance,
    X, inferInstance, inferInstance, inferInstance, Y, inferInstance, hY_ne, hY_bdd,
    hA_cloud, hB_cloud, ⟨e⟩, hdist0, ?_⟩
  rw [hdist0, hdiamX, hdiamY]
  norm_num

end Example1ShiftAndRepair

end Papers.arxiv_2504_14629
