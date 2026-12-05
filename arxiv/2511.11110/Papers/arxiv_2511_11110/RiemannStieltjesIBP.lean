module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11110.RiemannStieltjes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Riemann-Stieltjes Integration by Parts and Oscillatory Counterexample

This module establishes Young's multivariate integration by parts for restricted (product-tag)
multi-parameter Riemann-Stieltjes integrals, together with its unrestricted corollary under Vitali
and Hardy-Krause bounded variation, and constructs an explicit bivariate witness showing that
unrestricted Riemann-Stieltjes integrability fails without bounded variation on the second factor
even when all lower-dimensional face integrals and the restricted integral exist.

## Main declarations

* `Papers.arxiv_2511_11110.hasSubRestrictedRSIntegral_by_parts_anchor` and
  `Papers.arxiv_2511_11110.hasSubRestrictedRSIntegral_by_parts`: anchored and corner-spliced
  subset integration by parts for restricted Riemann-Stieltjes integrals.
* `Papers.arxiv_2511_11110.hasRestrictedRSIntegral_by_parts`: Young's multivariate integration
  by parts on `[s, t]` for restricted Riemann-Stieltjes integrals.
* `Papers.arxiv_2511_11110.hasUnrestrictedRSIntegral_by_parts_of_memBVHK_of_memBV`:
  unrestricted integration by parts when `f ∈ BVHK[s, t]` and `g ∈ BV[s, t]` are continuous.
* `Papers.arxiv_2511_11110.not_exists_hasUnrestrictedRSIntegral_exp_oscillatory`: explicit
  bivariate sharpness witness on `[0, 1]^2` with `Θ = (1, 1)`, `f(u) = exp(u_0 + u_1)`, and
  `g(u) = u_0 * oscillatoryPrimitive(u_1)`.

## Source correspondence

* Lemma 2.20 (`\label{lemma:ipp}`, `versio6.tex`, lines 354–370):
  `hasSubRestrictedRSIntegral_by_parts`, `hasRestrictedRSIntegral_by_parts`,
  `hasUnrestrictedRSIntegral_by_parts_of_memBVHK_of_memBV`.

## Formalization Notes and formalization notes

* In Section 2.2 (`versio6.tex`, lines 265–266, Lemma 2.20 `\label{lemma:ipp}` lines 354–370, and
  Remark 2.28 `\label{rem:existence}` lines 457–463 in `arXiv:2511.11110`), the text states that
  unrestricted Riemann-Stieltjes integrals are used throughout and invokes Young's integration by
  parts (`\cite{young1917multiple}`) to deduce the existence of $\int_s^t e^{\Theta \cdot u} dG(u)$
  in Remark 2.28 for an arbitrary continuous function $G$. Young's multivariate summation-by-parts
  argument maps product tags $(\tau^{(1)}_{i_1}, \dots, \tau^{(N)}_{i_N})$ to dual grid
  partitions, establishing integration by parts for restricted Riemann-Stieltjes integrals
  (`hasRestrictedRSIntegral_by_parts`). For unrestricted cell-dependent tags
  $\xi_{i_1,\dots,i_N}$ in dimension $N \ge 2$, existence of all face integrals
  $\int_{s_v}^{t_v} [g(r) d_v f(r)]_{s_{-v}}^{t_{-v}}$ does not imply existence of the
  unrestricted integral $\int_s^t f(r) dg(r)$ when $g$ has unbounded variation: on $[0, 1]^2$ with
  $\Theta = (1, 1)$, $f(u) = e^{u_0 + u_1}$, and
  $g(u) = u_0 \cdot \mathrm{oscillatoryPrimitive}(u_1)$, all hypotheses of Remark 2.28 and Lemma
  2.20 hold and the restricted integral exists, whereas the unrestricted integral fails to exist
  (`not_exists_hasUnrestrictedRSIntegral_exp_oscillatory`). Interpreting the oriented integral via
  restricted product tags preserves Lemma 2.20, Remark 2.28, and all downstream calculus
  identities unconditionally while agreeing with unrestricted integrals whenever the integrator has
  bounded Vitali variation.
-/

public section

open scoped ENNReal
open MeasureTheory Set Filter

namespace Papers.arxiv_2511_11110

section IntegrationByParts

variable {N : ℕ}

private def dualPts1D {a b : ℝ} (n : ℕ) (τ : Fin n → ℝ) (i : Fin (n + 2)) : ℝ :=
  if i.1 = 0 then a
  else if h : i.1 - 1 < n then τ ⟨i.1 - 1, h⟩
  else b

private theorem dualPts1D_zero {a b : ℝ} (n : ℕ) (τ : Fin n → ℝ) :
    dualPts1D (a := a) (b := b) n τ 0 = a := by
  simp [dualPts1D]

private theorem dualPts1D_last {a b : ℝ} (n : ℕ) (τ : Fin n → ℝ) :
    dualPts1D (a := a) (b := b) n τ (Fin.last (n + 1)) = b := by
  simp [dualPts1D, Fin.last]

private theorem dualPts1D_castSucc_succ {a b : ℝ} (n : ℕ) (τ : Fin n → ℝ) (k : Fin n) :
    dualPts1D (a := a) (b := b) n τ k.castSucc.succ = τ k := by
  simp [dualPts1D, k.2]

private theorem dualPts1D_castSucc_le_pts {a b : ℝ} (P : Partition1D a b) (τ : Fin P.n → ℝ)
    (hτ : ∀ k : Fin P.n, τ k ∈ Set.Icc (P.lower k) (P.upper k)) (j : Fin (P.n + 1)) :
    dualPts1D (a := a) (b := b) P.n τ j.castSucc ≤ P.pts j ∧
      P.pts j - dualPts1D (a := a) (b := b) P.n τ j.castSucc ≤ P.mesh := by
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [dualPts1D_zero, P.first_eq, P.mesh_nonneg]
  · have hcs : k.succ.castSucc = k.castSucc.succ := rfl
    rw [hcs, dualPts1D_castSucc_succ, ← P.upper_apply]
    have hk := hτ k
    have hmesh : P.upper k - P.lower k ≤ P.mesh :=
      (le_abs_self _).trans (P.abs_sub_le_mesh k)
    exact ⟨hk.2, by linarith [hk.1]⟩

private theorem pts_le_dualPts1D_succ {a b : ℝ} (P : Partition1D a b) (τ : Fin P.n → ℝ)
    (hτ : ∀ k : Fin P.n, τ k ∈ Set.Icc (P.lower k) (P.upper k)) (j : Fin (P.n + 1)) :
    P.pts j ≤ dualPts1D (a := a) (b := b) P.n τ j.succ ∧
      dualPts1D (a := a) (b := b) P.n τ j.succ - P.pts j ≤ P.mesh := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · have hlast : (Fin.last P.n).succ = Fin.last (P.n + 1) := rfl
    rw [hlast, dualPts1D_last, P.last_eq]
    simp [P.mesh_nonneg]
  · rw [dualPts1D_castSucc_succ, ← P.lower_apply]
    have hk := hτ k
    have hmesh : P.upper k - P.lower k ≤ P.mesh :=
      (le_abs_self _).trans (P.abs_sub_le_mesh k)
    exact ⟨hk.1, by linarith [hk.2]⟩

private def dualPartition1D {a b : ℝ} (P : Partition1D a b) (τ : Fin P.n → ℝ)
    (hτ : ∀ k : Fin P.n, τ k ∈ Set.Icc (P.lower k) (P.upper k)) : Partition1D a b where
  n := P.n + 1
  pts := dualPts1D P.n τ
  first_eq := dualPts1D_zero P.n τ
  last_eq := dualPts1D_last P.n τ
  mono := Fin.monotone_iff_le_succ.mpr fun j ↦
    (dualPts1D_castSucc_le_pts P τ hτ j).1.trans (pts_le_dualPts1D_succ P τ hτ j).1

private theorem dualPartition1D_pts_mem {a b : ℝ} (P : Partition1D a b) (τ : Fin P.n → ℝ)
    (hτ : ∀ k : Fin P.n, τ k ∈ Set.Icc (P.lower k) (P.upper k))
    (j : Fin (dualPartition1D P τ hτ).n) :
    P.pts j ∈ Set.Icc ((dualPartition1D P τ hτ).lower j)
      ((dualPartition1D P τ hτ).upper j) := by
  rw [Partition1D.lower_apply, Partition1D.upper_apply]
  exact ⟨(dualPts1D_castSucc_le_pts P τ hτ j).1, (pts_le_dualPts1D_succ P τ hτ j).1⟩

private theorem dualPartition1D_mesh_le {a b : ℝ} (P : Partition1D a b) (τ : Fin P.n → ℝ)
    (hτ : ∀ k : Fin P.n, τ k ∈ Set.Icc (P.lower k) (P.upper k)) :
    (dualPartition1D P τ hτ).mesh ≤ 2 * P.mesh := by
  rw [(dualPartition1D P τ hτ).mesh_le_iff (mul_nonneg zero_le_two P.mesh_nonneg)]
  intro j
  rw [abs_of_nonneg (sub_nonneg.mpr ((dualPartition1D P τ hτ).lower_le_upper j))]
  let j' : Fin (P.n + 1) := j
  have h₁ := (dualPts1D_castSucc_le_pts P τ hτ j').2
  have h₂ := (pts_le_dualPts1D_succ P τ hτ j').2
  rw [Partition1D.lower_apply, Partition1D.upper_apply]
  have hup : (dualPartition1D P τ hτ).pts j.succ =
      dualPts1D (a := a) (b := b) P.n τ j'.succ := rfl
  have hlow : (dualPartition1D P τ hτ).pts j.castSucc =
      dualPts1D (a := a) (b := b) P.n τ j'.castSucc := rfl
  change (dualPartition1D P τ hτ).pts j.succ - (dualPartition1D P τ hτ).pts j.castSucc ≤ 2 * P.mesh
  rw [hup, hlow]
  linarith

private theorem sum_by_parts_1D {a b : ℝ} (P : Partition1D a b) (τ : Fin P.n → ℝ)
    (hτ : ∀ k : Fin P.n, τ k ∈ Set.Icc (P.lower k) (P.upper k)) (φ ψ : ℝ → ℝ) :
    (∑ k : Fin P.n, φ (τ k) * (ψ (P.upper k) - ψ (P.lower k))) =
      (φ b * ψ b - φ a * ψ a) -
        ∑ j : Fin (dualPartition1D P τ hτ).n,
          ψ (P.pts j) * (φ ((dualPartition1D P τ hτ).upper j) -
            φ ((dualPartition1D P τ hτ).lower j)) := by
  have hs₁ : (∑ j : Fin (P.n + 1), ψ (P.pts j) * φ (dualPts1D (a := a) (b := b) P.n τ j.succ)) =
      (∑ k : Fin P.n, ψ (P.pts k.castSucc) * φ (τ k)) + ψ b * φ b := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (Fin.last P.n).succ = Fin.last (P.n + 1) := rfl
    simp only [dualPts1D_castSucc_succ, hlast, dualPts1D_last, P.last_eq]
  have hs₂ : (∑ j : Fin (P.n + 1),
        ψ (P.pts j) * φ (dualPts1D (a := a) (b := b) P.n τ j.castSucc)) =
      ψ a * φ a + ∑ k : Fin P.n, ψ (P.pts k.succ) * φ (τ k) := by
    rw [Fin.sum_univ_succ]
    have hcs : ∀ k : Fin P.n, k.succ.castSucc = k.castSucc.succ := fun _ ↦ rfl
    simp only [Fin.castSucc_zero, dualPts1D_zero, P.first_eq, hcs, dualPts1D_castSucc_succ]
  have hL : (∑ k : Fin P.n, φ (τ k) * (ψ (P.upper k) - ψ (P.lower k))) =
      ∑ k : Fin P.n, φ (τ k) * (ψ (P.pts k.succ) - ψ (P.pts k.castSucc)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Partition1D.upper_apply, Partition1D.lower_apply]
  have hR : (∑ j : Fin (dualPartition1D P τ hτ).n,
        ψ (P.pts j) * (φ ((dualPartition1D P τ hτ).upper j) -
          φ ((dualPartition1D P τ hτ).lower j))) =
      ∑ j : Fin (P.n + 1), ψ (P.pts j) *
        (φ (dualPts1D (a := a) (b := b) P.n τ j.succ) -
          φ (dualPts1D (a := a) (b := b) P.n τ j.castSucc)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Partition1D.upper_apply, Partition1D.lower_apply]
    rfl
  rw [hL, hR]
  simp only [mul_sub, Finset.sum_sub_distrib, hs₁, hs₂]
  have hmul_comm : ∀ x y : ℝ, φ x * ψ y = ψ y * φ x := fun x y ↦ mul_comm (φ x) (ψ y)
  simp only [hmul_comm]
  ring

private def dualSubPartition {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) (τ : ∀ m : v, Fin (P m).n → ℝ) (hτ : IsValidProdSubTag P τ) :
    SubGridPartition v s t :=
  fun m ↦ dualPartition1D (P m) (τ m) (isValidProdSubTag_iff.mp hτ m)

private def dualProdTag {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) (τ : ∀ m : v, Fin (P m).n → ℝ) (hτ : IsValidProdSubTag P τ) :
    ∀ m : v, Fin (dualSubPartition P τ hτ m).n → ℝ :=
  fun m ↦ (P m).pts

private theorem isValidProdSubTag_dualProdTag {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) (τ : ∀ m : v, Fin (P m).n → ℝ) (hτ : IsValidProdSubTag P τ) :
    IsValidProdSubTag (dualSubPartition P τ hτ) (dualProdTag P τ hτ) :=
  isValidProdSubTag_iff.mpr fun m j ↦
    dualPartition1D_pts_mem (P m) (τ m) (isValidProdSubTag_iff.mp hτ m) j

private theorem mesh_dualSubPartition_le {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) (τ : ∀ m : v, Fin (P m).n → ℝ) (hτ : IsValidProdSubTag P τ) :
    (dualSubPartition P τ hτ).mesh ≤ 2 * P.mesh :=
  ((dualSubPartition P τ hτ).mesh_le_iff (mul_nonneg zero_le_two P.mesh_nonneg)).mpr fun m ↦
    (dualPartition1D_mesh_le (P m) (τ m) (isValidProdSubTag_iff.mp hτ m)).trans
      (mul_le_mul_of_nonneg_left (P.coord_mesh_le m) zero_le_two)

private def restrictSubGrid {u v : Finset (Fin N)} (hvu : v ⊆ u) {s t : Fin N → ℝ}
    (Q : SubGridPartition u s t) : SubGridPartition v s t :=
  fun m ↦ Q ⟨m.1, hvu m.2⟩

private def restrictProdTag {u v : Finset (Fin N)} (hvu : v ⊆ u) {s t : Fin N → ℝ}
    {Q : SubGridPartition u s t} (σ : ∀ m : u, Fin (Q m).n → ℝ) :
    ∀ m : v, Fin (restrictSubGrid hvu Q m).n → ℝ :=
  fun m ↦ σ ⟨m.1, hvu m.2⟩

private theorem isValidProdSubTag_restrict {u v : Finset (Fin N)} (hvu : v ⊆ u)
    {s t : Fin N → ℝ} {Q : SubGridPartition u s t} {σ : ∀ m : u, Fin (Q m).n → ℝ}
    (hσ : IsValidProdSubTag Q σ) :
    IsValidProdSubTag (restrictSubGrid hvu Q) (restrictProdTag hvu σ) :=
  isValidProdSubTag_iff.mpr fun m k ↦ isValidProdSubTag_iff.mp hσ ⟨m.1, hvu m.2⟩ k

private theorem mesh_restrictSubGrid_le {u v : Finset (Fin N)} (hvu : v ⊆ u)
    {s t : Fin N → ℝ} (Q : SubGridPartition u s t) :
    (restrictSubGrid hvu Q).mesh ≤ Q.mesh :=
  ((restrictSubGrid hvu Q).mesh_le_iff Q.mesh_nonneg).mpr fun m ↦
    Q.coord_mesh_le ⟨m.1, hvu m.2⟩

private theorem subProdRSSum_insert_right {j : Fin N} {w : Finset (Fin N)} (hj : j ∉ w)
    (f g : (Fin N → ℝ) → ℝ) {s t : Fin N → ℝ} (z : Fin N → ℝ)
    (P : SubGridPartition (insert j w) s t) (τ : ∀ m : ↥(insert j w), Fin (P m).n → ℝ) :
    let jMem : ↥(insert j w) := ⟨j, Finset.mem_insert_self j w⟩
    let Pw := restrictSubGrid (Finset.subset_insert j w) P
    let τw := restrictProdTag (Finset.subset_insert j w) τ
    subProdRSSum (insert j w) f g z P τ =
      ∑ c' : Pw.Idx, ∑ k : Fin (P jMem).n,
        f (prodTagPoint Pw (Function.update z j (τ jMem k)) τw c') *
          (subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z)
              (Function.update z j ((P jMem).upper k)) -
            subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z)
              (Function.update z j ((P jMem).lower k))) := by
  intro jMem Pw τw
  let e : P.Idx ≃ Fin (P jMem).n × Pw.Idx :=
    { toFun := fun c ↦ (c jMem, fun m ↦ c ⟨m.1, Finset.mem_insert_of_mem m.2⟩)
      invFun := fun p m ↦
        if hmj : m.1 = j then
          Fin.cast (congrArg (fun x ↦ (P x).n) (Subtype.ext hmj.symm)) p.1
        else p.2 ⟨m.1, (Finset.mem_insert.mp m.2).resolve_left hmj⟩
      left_inv := fun c ↦ by
        ext m; by_cases hmj : m.1 = j
        · have hm : m = jMem := Subtype.ext hmj; subst hm; simp
        · simp [hmj]
      right_inv := fun ⟨k, c'⟩ ↦
        Prod.ext (by simp [jMem]) (funext fun m ↦ by
          have hne : m.1 ≠ j := fun h ↦ hj (h ▸ m.2); simp [hne]) }
  rw [subProdRSSum_def, subRSSum_def, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  let c := e.symm (k, c')
  have hpt : prodTagPoint P z τ c = prodTagPoint Pw (Function.update z j (τ jMem k)) τw c' := by
    ext i
    by_cases hij : i = j
    · subst hij
      rw [prodTagPoint_of_mem P z τ c (Finset.mem_insert_self i w),
        prodTagPoint_of_notMem Pw _ τw c' hj]
      simp [c, e, jMem]
    · by_cases hiw : i ∈ w
      · rw [prodTagPoint_of_mem P z τ c (Finset.mem_insert_of_mem hiw),
          prodTagPoint_of_mem Pw _ τw c' hiw]
        simp [c, e, τw, restrictProdTag, hij]
      · have hnins : i ∉ insert j w := by simp [hij, hiw]
        rw [prodTagPoint_of_notMem P z τ c hnins, prodTagPoint_of_notMem Pw _ τw c' hiw]
        simp [Function.update, hij]
  have hlow_j : P.cellLower c z j = (P jMem).lower k := by
    rw [P.cellLower_of_mem c z (Finset.mem_insert_self j w)]; simp [c, e, jMem]
  have hup_j : P.cellUpper c z j = (P jMem).upper k := by
    rw [P.cellUpper_of_mem c z (Finset.mem_insert_self j w)]; simp [c, e, jMem]
  have hinc : subRectIncrement w g (P.cellLower c z) (P.cellUpper c z) =
      subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z) := by
    ext r
    refine subRectIncrement_congr (fun _ ↦ rfl) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [P.cellLower_of_mem c z (Finset.mem_insert_of_mem hi), Pw.cellLower_of_mem c' z hi]
      simp [Pw, restrictSubGrid, c, e, hij]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [P.cellUpper_of_mem c z (Finset.mem_insert_of_mem hi), Pw.cellUpper_of_mem c' z hi]
      simp [Pw, restrictSubGrid, c, e, hij]
  rw [hpt, subRectIncrement_insert hj, hlow_j, hup_j, hinc, coordDiff_apply]

private theorem subProdRSSum_insert_coordDiff {j : Fin N} {w : Finset (Fin N)} (hj : j ∉ w)
    (f g : (Fin N → ℝ) → ℝ) {s t : Fin N → ℝ} (z : Fin N → ℝ)
    (P : SubGridPartition (insert j w) s t) (τ : ∀ m : ↥(insert j w), Fin (P m).n → ℝ) :
    let jMem : ↥(insert j w) := ⟨j, Finset.mem_insert_self j w⟩
    let Pw := restrictSubGrid (Finset.subset_insert j w) P
    let τw := restrictProdTag (Finset.subset_insert j w) τ
    subProdRSSum (insert j w) f g z P τ =
      ∑ k : Fin (P jMem).n,
        subProdRSSum w f (coordDiff j ((P jMem).lower k) ((P jMem).upper k) g)
          (Function.update z j (τ jMem k)) Pw τw := by
  intro jMem Pw τw
  rw [subProdRSSum_insert_right hj, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [subProdRSSum_def, subRSSum_def]
  refine Finset.sum_congr rfl fun c' _ ↦ congrArg (f _ * ·) ?_
  let y := τ jMem k
  have hcd : subRectIncrement w (coordDiff j ((P jMem).lower k) ((P jMem).upper k) g)
        (Pw.cellLower c' (Function.update z j y)) (Pw.cellUpper c' (Function.update z j y))
        (Function.update z j y) =
      subRectIncrement (insert j w) g
        (Function.update (Pw.cellLower c' z) j ((P jMem).lower k))
        (Function.update (Pw.cellUpper c' z) j ((P jMem).upper k)) z := by
    rw [subRectIncrement_insert_coordDiff hj, subRectIncrement_def, subRectIncrement_def]
    simp only [Function.update_self]
    refine Finset.sum_congr rfl fun q _ ↦ congrArg ((-1 : ℝ) ^ Finset.card q * ·) ?_
    have hx_eq : ∀ c0 : ℝ,
        Function.update
          (coordSplice w
            (coordSplice q (Pw.cellLower c' (Function.update z j y))
              (Pw.cellUpper c' (Function.update z j y)))
            (Function.update z j y)) j c0 =
        Function.update
          (coordSplice w
            (coordSplice q (Function.update (Pw.cellLower c' z) j ((P jMem).lower k))
              (Function.update (Pw.cellUpper c' z) j ((P jMem).upper k))) z) j c0 := by
      intro c0; ext i
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hiw : i ∈ w
        · by_cases hiq : i ∈ q <;> simp [Function.update, hij, hiw, hiq]
        · simp [Function.update, hij, hiw]
    simp only [coordDiff_apply, hx_eq]
  rw [hcd, subRectIncrement_insert hj, coordDiff_apply]
  simp only [Function.update_self]
  have hlow_eq : subRectIncrement w g
      (Function.update (Pw.cellLower c' z) j ((P jMem).lower k))
      (Function.update (Pw.cellUpper c' z) j ((P jMem).upper k)) =
      subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z) := by
    ext r
    refine subRectIncrement_congr (fun _ ↦ rfl) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi); simp [Function.update, hij]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi); simp [Function.update, hij]
  rw [hlow_eq]

private theorem subProdRSSum_eq_sum_dual (u : Finset (Fin N)) (f g : (Fin N → ℝ) → ℝ)
    {s t : Fin N → ℝ} (z : Fin N → ℝ) (P : SubGridPartition u s t)
    (τ : ∀ m : u, Fin (P m).n → ℝ) (hτ : IsValidProdSubTag P τ) :
    subProdRSSum u f g z P τ =
      ∑ v ∈ u.powerset.attach, (-1 : ℝ) ^ v.1.card *
        subRectIncrement (u \ v.1)
          (fun r ↦ subProdRSSum v.1 g f r
            (restrictSubGrid (Finset.mem_powerset.mp v.2) (dualSubPartition P τ hτ))
            (restrictProdTag (Finset.mem_powerset.mp v.2) (dualProdTag P τ hτ))) s t z := by
  induction u using Finset.induction_on generalizing f z with
  | empty =>
      rw [subProdRSSum_empty]
      let F0 : Finset (Fin N) → ℝ := fun v ↦
        if hv : v ⊆ ∅ then
          (-1 : ℝ) ^ v.card *
            subRectIncrement (∅ \ v)
              (fun r ↦ subProdRSSum v g f r (restrictSubGrid hv (dualSubPartition P τ hτ))
                (restrictProdTag hv (dualProdTag P τ hτ))) s t z
        else 0
      have hatt0 : (∑ v ∈ (∅ : Finset (Fin N)).powerset.attach,
          (-1 : ℝ) ^ v.1.card *
            subRectIncrement (∅ \ v.1)
              (fun r ↦ subProdRSSum v.1 g f r
                (restrictSubGrid (Finset.mem_powerset.mp v.2) (dualSubPartition P τ hτ))
                (restrictProdTag (Finset.mem_powerset.mp v.2) (dualProdTag P τ hτ))) s t z) =
          ∑ v ∈ (∅ : Finset (Fin N)).powerset, F0 v := by
        rw [← Finset.sum_attach (∅ : Finset (Fin N)).powerset F0]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rcases v with ⟨v, hv⟩
        have hv' : v = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp hv)
        subst hv'
        simp [F0]
      rw [hatt0, Finset.powerset_empty, Finset.sum_singleton]
      simp [F0, subProdRSSum_empty, mul_comm]
  | insert j w hj ih =>
      let jMem : ↥(insert j w) := ⟨j, Finset.mem_insert_self j w⟩
      let Pw := restrictSubGrid (Finset.subset_insert j w) P
      let τw := restrictProdTag (Finset.subset_insert j w) τ
      let hτw : IsValidProdSubTag Pw τw := isValidProdSubTag_restrict _ hτ
      let Q := dualSubPartition P τ hτ
      let σ := dualProdTag P τ hτ
      have hstep1 : subProdRSSum (insert j w) f g z P τ =
          (subProdRSSum w f g (Function.update z j (t j)) Pw τw -
            subProdRSSum w f g (Function.update z j (s j)) Pw τw) -
          ∑ l : Fin (Q jMem).n,
            subProdRSSum w (coordDiff j ((Q jMem).lower l) ((Q jMem).upper l) f) g
              (Function.update z j (σ jMem l)) Pw τw := by
        rw [subProdRSSum_insert_right hj]
        have h1d : ∀ c' : Pw.Idx,
            (∑ k : Fin (P jMem).n,
              f (prodTagPoint Pw (Function.update z j (τ jMem k)) τw c') *
                (subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z)
                    (Function.update z j ((P jMem).upper k)) -
                  subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z)
                    (Function.update z j ((P jMem).lower k)))) =
            (f (prodTagPoint Pw (Function.update z j (t j)) τw c') *
                subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z)
                  (Function.update z j (t j)) -
              f (prodTagPoint Pw (Function.update z j (s j)) τw c') *
                subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z)
                  (Function.update z j (s j))) -
            ∑ l : Fin (Q jMem).n,
              subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z)
                (Function.update z j (σ jMem l)) *
              (f (prodTagPoint Pw (Function.update z j ((Q jMem).upper l)) τw c') -
                f (prodTagPoint Pw (Function.update z j ((Q jMem).lower l)) τw c')) :=
          fun c' ↦ sum_by_parts_1D (P jMem) (τ jMem) (isValidProdSubTag_iff.mp hτ jMem)
            (fun y ↦ f (prodTagPoint Pw (Function.update z j y) τw c'))
            (fun y ↦ subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z)
              (Function.update z j y))
        have h1d' : (∑ c' : Pw.Idx, ∑ k : Fin (P jMem).n,
              f (prodTagPoint Pw (Function.update z j (τ jMem k)) τw c') *
                (subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z)
                    (Function.update z j ((P jMem).upper k)) -
                  subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z)
                    (Function.update z j ((P jMem).lower k)))) =
            ∑ c' : Pw.Idx,
              ((f (prodTagPoint Pw (Function.update z j (t j)) τw c') *
                  subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z)
                    (Function.update z j (t j)) -
                f (prodTagPoint Pw (Function.update z j (s j)) τw c') *
                  subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z)
                    (Function.update z j (s j))) -
              ∑ l : Fin (Q jMem).n,
                subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z)
                  (Function.update z j (σ jMem l)) *
                (f (prodTagPoint Pw (Function.update z j ((Q jMem).upper l)) τw c') -
                  f (prodTagPoint Pw (Function.update z j ((Q jMem).lower l)) τw c'))) :=
          Finset.sum_congr rfl fun c' _ ↦ h1d c'
        rw [h1d']
        simp only [Finset.sum_sub_distrib]
        congr 1
        · congr 1 <;>
          · rw [subProdRSSum_def, subRSSum_def]
            refine Finset.sum_congr rfl fun c' _ ↦ congrArg (f _ * ·)
              (subRectIncrement_congr (fun _ ↦ rfl)
                (fun i hi ↦ by rw [Pw.cellLower_of_mem c' z hi, Pw.cellLower_of_mem c' _ hi])
                (fun i hi ↦ by rw [Pw.cellUpper_of_mem c' z hi, Pw.cellUpper_of_mem c' _ hi])
                (fun _ _ ↦ rfl))
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [subProdRSSum_def, subRSSum_def]
          refine Finset.sum_congr rfl fun c' _ ↦ ?_
          have hcd_pt : ∀ y : ℝ,
              prodTagPoint Pw (Function.update z j y) τw c' =
                Function.update (prodTagPoint Pw (Function.update z j (σ jMem l)) τw c') j y := by
            intro y; ext i
            by_cases hij : i = j
            · subst hij; simp [hj]
            · by_cases hiw : i ∈ w <;> simp [Function.update, hij, hiw]
          have hinc_eq : subRectIncrement w g (Pw.cellLower c' z) (Pw.cellUpper c' z)
                (Function.update z j (σ jMem l)) =
              subRectIncrement w g (Pw.cellLower c' (Function.update z j (σ jMem l)))
                (Pw.cellUpper c' (Function.update z j (σ jMem l)))
                (Function.update z j (σ jMem l)) :=
            subRectIncrement_congr (fun _ ↦ rfl)
              (fun i hi ↦ by rw [Pw.cellLower_of_mem c' z hi, Pw.cellLower_of_mem c' _ hi])
              (fun i hi ↦ by rw [Pw.cellUpper_of_mem c' z hi, Pw.cellUpper_of_mem c' _ hi])
              (fun _ _ ↦ rfl)
          rw [hcd_pt ((Q jMem).upper l), hcd_pt ((Q jMem).lower l), hinc_eq, ← coordDiff_apply,
            mul_comm]
      rw [hstep1]
      let DualTerm : ∀ v : Finset (Fin N), v ⊆ insert j w → (Fin N → ℝ) → ℝ :=
        fun v hv r ↦ subProdRSSum v g f r (restrictSubGrid hv Q) (restrictProdTag hv σ)
      have hrhs : (∑ v ∈ (insert j w).powerset.attach, (-1 : ℝ) ^ v.1.card *
            subRectIncrement (insert j w \ v.1)
              (DualTerm v.1 (Finset.mem_powerset.mp v.2)) s t z) =
          (∑ v ∈ w.powerset.attach, (-1 : ℝ) ^ v.1.card *
            subRectIncrement (insert j w \ v.1)
              (DualTerm v.1 ((Finset.mem_powerset.mp v.2).trans (Finset.subset_insert j w)))
              s t z) +
          ∑ v ∈ w.powerset.attach, (-1 : ℝ) ^ (insert j v.1).card *
            subRectIncrement (insert j w \ insert j v.1)
              (DualTerm (insert j v.1) (Finset.insert_subset_insert j
                (Finset.mem_powerset.mp v.2))) s t z := by
        let F : Finset (Fin N) → ℝ := fun v ↦
          if hv : v ⊆ insert j w then
            (-1 : ℝ) ^ v.card * subRectIncrement (insert j w \ v) (DualTerm v hv) s t z
          else 0
        have hatt1 : (∑ v ∈ (insert j w).powerset.attach, (-1 : ℝ) ^ v.1.card *
            subRectIncrement (insert j w \ v.1)
              (DualTerm v.1 (Finset.mem_powerset.mp v.2)) s t z) =
            ∑ v ∈ (insert j w).powerset, F v := by
          rw [← Finset.sum_attach (insert j w).powerset F]
          exact Finset.sum_congr rfl fun v _ ↦ by simp [F, Finset.mem_powerset.mp v.2]
        rw [hatt1, Finset.sum_powerset_insert hj]
        congr 1
        · rw [← Finset.sum_attach w.powerset F]
          exact Finset.sum_congr rfl fun v _ ↦ by
            have hv' : v.1 ⊆ insert j w :=
              (Finset.mem_powerset.mp v.2).trans (Finset.subset_insert j w)
            simp [F, hv']
        · rw [← Finset.sum_attach w.powerset (fun v ↦ F (insert j v))]
          exact Finset.sum_congr rfl fun v _ ↦ by
            have hv' : insert j v.1 ⊆ insert j w :=
              Finset.insert_subset_insert j (Finset.mem_powerset.mp v.2)
            simp [F, hv']
      rw [hrhs, ih f (Function.update z j (t j)) Pw τw hτw,
        ih f (Function.update z j (s j)) Pw τw hτw, ← Finset.sum_sub_distrib]
      have hpart1 : (∑ v ∈ w.powerset.attach,
          ((-1 : ℝ) ^ v.1.card *
              subRectIncrement (w \ v.1)
                (fun r ↦ subProdRSSum v.1 g f r
                  (restrictSubGrid (Finset.mem_powerset.mp v.2) (dualSubPartition Pw τw hτw))
                  (restrictProdTag (Finset.mem_powerset.mp v.2) (dualProdTag Pw τw hτw)))
                s t (Function.update z j (t j)) -
            (-1 : ℝ) ^ v.1.card *
              subRectIncrement (w \ v.1)
                (fun r ↦ subProdRSSum v.1 g f r
                  (restrictSubGrid (Finset.mem_powerset.mp v.2) (dualSubPartition Pw τw hτw))
                  (restrictProdTag (Finset.mem_powerset.mp v.2) (dualProdTag Pw τw hτw)))
                s t (Function.update z j (s j)))) =
          ∑ v ∈ w.powerset.attach, (-1 : ℝ) ^ v.1.card *
            subRectIncrement (insert j w \ v.1)
              (DualTerm v.1 ((Finset.mem_powerset.mp v.2).trans (Finset.subset_insert j w)))
              s t z := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hjv : j ∉ v.1 := fun h ↦ hj (Finset.mem_powerset.mp v.2 h)
        have hjwv : j ∉ w \ v.1 := fun h ↦ hj (Finset.mem_sdiff.mp h).1
        have hsdiff : insert j w \ v.1 = insert j (w \ v.1) := by
          ext k; by_cases hk : k = j <;> simp [hk, hjv]
        have hfun : (fun r ↦ subProdRSSum v.1 g f r
              (restrictSubGrid (Finset.mem_powerset.mp v.2) (dualSubPartition Pw τw hτw))
              (restrictProdTag (Finset.mem_powerset.mp v.2) (dualProdTag Pw τw hτw))) =
            DualTerm v.1 ((Finset.mem_powerset.mp v.2).trans (Finset.subset_insert j w)) := rfl
        rw [hfun, hsdiff, subRectIncrement_insert hjwv, coordDiff_apply, mul_sub]
      have hpart2 : -(∑ l : Fin (Q jMem).n,
          subProdRSSum w (coordDiff j ((Q jMem).lower l) ((Q jMem).upper l) f) g
            (Function.update z j (σ jMem l)) Pw τw) =
          ∑ v ∈ w.powerset.attach, (-1 : ℝ) ^ (insert j v.1).card *
            subRectIncrement (insert j w \ insert j v.1)
              (DualTerm (insert j v.1) (Finset.insert_subset_insert j
                (Finset.mem_powerset.mp v.2))) s t z := by
        simp_rw [fun l ↦ ih (coordDiff j ((Q jMem).lower l) ((Q jMem).upper l) f)
          (Function.update z j (σ jMem l)) Pw τw hτw]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hjv : j ∉ v.1 := fun h ↦ hj (Finset.mem_powerset.mp v.2 h)
        have hjwv : j ∉ w \ v.1 := fun h ↦ hj (Finset.mem_sdiff.mp h).1
        have hsdiff : insert j w \ insert j v.1 = w \ v.1 := by
          ext k; by_cases hk : k = j <;> simp [hk, hj]
        rw [Finset.card_insert_of_notMem hjv, pow_succ, hsdiff, ← Finset.mul_sum]
        have hupd : ∀ l : Fin (Q jMem).n,
            subRectIncrement (w \ v.1)
              (fun r ↦ subProdRSSum v.1 g
                (coordDiff j ((Q jMem).lower l) ((Q jMem).upper l) f) r
                (restrictSubGrid (Finset.mem_powerset.mp v.2) (dualSubPartition Pw τw hτw))
                (restrictProdTag (Finset.mem_powerset.mp v.2) (dualProdTag Pw τw hτw)))
              s t (Function.update z j (σ jMem l)) =
            subRectIncrement (w \ v.1)
              (fun r ↦ subProdRSSum v.1 g
                (coordDiff j ((Q jMem).lower l) ((Q jMem).upper l) f)
                (Function.update r j (σ jMem l))
                (restrictSubGrid (Finset.mem_powerset.mp v.2) (dualSubPartition Pw τw hτw))
                (restrictProdTag (Finset.mem_powerset.mp v.2) (dualProdTag Pw τw hτw)))
              s t z := fun l ↦ by
          rw [subRectIncrement_def, subRectIncrement_def]
          refine Finset.sum_congr rfl fun q _ ↦ congrArg ((-1 : ℝ) ^ q.card * ·) ?_
          rw [update_coordSplice_of_notMem _ _ hjwv]
        simp_rw [hupd]
        rw [← subRectIncrement_sum]
        have hsum_in : (fun x ↦ ∑ l : Fin (Q jMem).n,
              subProdRSSum v.1 g (coordDiff j ((Q jMem).lower l) ((Q jMem).upper l) f)
                (Function.update x j (σ jMem l))
                (restrictSubGrid (Finset.mem_powerset.mp v.2) (dualSubPartition Pw τw hτw))
                (restrictProdTag (Finset.mem_powerset.mp v.2) (dualProdTag Pw τw hτw))) =
            DualTerm (insert j v.1)
              (Finset.insert_subset_insert j (Finset.mem_powerset.mp v.2)) := by
          ext x
          exact (subProdRSSum_insert_coordDiff hjv g f x
            (restrictSubGrid (Finset.insert_subset_insert j (Finset.mem_powerset.mp v.2)) Q)
            (restrictProdTag (Finset.insert_subset_insert j (Finset.mem_powerset.mp v.2)) σ)).symm
        rw [hsum_in]
        ring
      rw [hpart1, sub_eq_add_neg _ (∑ l : Fin (Q jMem).n, _), hpart2]

/-- General anchored integration by parts for restricted sub-grid Riemann-Stieltjes integrals: if
`hst : ∀ m ∈ u, s m ≤ t m` and all corner-spliced lower-dimensional restricted integrals of `g`
with respect to `f` exist on nonempty `v ⊆ u`, then the restricted integral of `f` with respect to
`g` along `u` anchored at `z` also exists. -/
theorem hasSubRestrictedRSIntegral_by_parts_anchor {u : Finset (Fin N)}
    {f g : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} (hst : ∀ m ∈ u, s m ≤ t m)
    (J : Finset (Fin N) → Finset (Fin N) → ℝ)
    (hJ : ∀ v ∈ u.powerset.erase ∅, ∀ w ∈ (u \ v).powerset,
      HasSubRestrictedRSIntegral v g f s t (coordSplice (u \ v) (coordSplice w s t) z) (J v w)) :
    HasSubRestrictedRSIntegral u f g s t z
      (subRectIncrement u (fun r ↦ f r * g r) s t z +
        ∑ v ∈ u.powerset.erase ∅, (-1 : ℝ) ^ v.card *
          ∑ w ∈ (u \ v).powerset, (-1 : ℝ) ^ w.card * J v w) := by
  classical
  by_cases hu : u = ∅
  · subst hu; simp [mul_comm]
  have hu_ne : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr hu
  rw [hasSubRestrictedRSIntegral_of_nonempty_iff hu_ne]
  refine ⟨hst, fun ε hε ↦ ?_⟩
  let idxSet : Finset (Finset (Fin N) × Finset (Fin N)) :=
    (u.powerset.erase ∅).biUnion fun v ↦ ((u \ v).powerset).image fun w ↦ (v, w)
  let M : ℝ := (idxSet.card : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  let η : ℝ := ε / M
  have hη_pos : 0 < η := div_pos hε hM_pos
  have hex_δ : ∀ p : Finset (Fin N) × Finset (Fin N), ∃ δ > 0,
      p ∈ idxSet → ∀ (R : SubGridPartition p.1 s t), R.mesh < δ →
        ∀ σ, IsValidProdSubTag R σ →
          |subProdRSSum p.1 g f (coordSplice (u \ p.1) (coordSplice p.2 s t) z) R σ -
            J p.1 p.2| < η := by
    intro ⟨v, w⟩
    by_cases hp : (v, w) ∈ idxSet
    · obtain ⟨v', hv', hw'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨w', hw'_mem, heq⟩ := Finset.mem_image.mp hw'
      cases heq
      have hv_ne : v.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv').1
      obtain ⟨_, hlim⟩ := (hasSubRestrictedRSIntegral_of_nonempty_iff_monotone hv_ne).mp
        (hJ v hv' w hw'_mem)
      obtain ⟨δ, hδ, hR⟩ := hlim η hη_pos
      exact ⟨δ, hδ, fun _ ↦ hR⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (hp h).elim⟩
  choose δp hδp_pos hδp using hex_δ
  let δ₀ : ℝ := if hne : idxSet.Nonempty then idxSet.inf' hne δp else 1
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun p _ ↦ hδp_pos p
    · exact zero_lt_one
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun P _ hPm τ hτ ↦ ?_⟩
  rw [subProdRSSum_eq_sum_dual u f g z P τ hτ]
  let G : Finset (Fin N) → ℝ := fun v ↦
    if hv : v ⊆ u then
      (-1 : ℝ) ^ v.card * subRectIncrement (u \ v)
        (fun r ↦ subProdRSSum v g f r (restrictSubGrid hv (dualSubPartition P τ hτ))
          (restrictProdTag hv (dualProdTag P τ hτ))) s t z
    else 0
  have hatt : (∑ v ∈ u.powerset.attach, (-1 : ℝ) ^ v.1.card *
        subRectIncrement (u \ v.1)
          (fun r ↦ subProdRSSum v.1 g f r
            (restrictSubGrid (Finset.mem_powerset.mp v.2) (dualSubPartition P τ hτ))
            (restrictProdTag (Finset.mem_powerset.mp v.2) (dualProdTag P τ hτ))) s t z) =
      ∑ v ∈ u.powerset, G v := by
    rw [← Finset.sum_attach u.powerset G]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [G, Finset.mem_powerset.mp v.2]
  rw [hatt, ← Finset.add_sum_erase u.powerset G (Finset.empty_mem_powerset u)]
  have hG0 : G ∅ = subRectIncrement u (fun r ↦ f r * g r) s t z := by
    simp only [G, Finset.empty_subset, ↓reduceDIte, Finset.card_empty, pow_zero, one_mul,
      Finset.sdiff_empty, subProdRSSum_empty]
    exact subRectIncrement_congr (fun _ ↦ mul_comm _ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
  rw [hG0, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ v ∈ u.powerset.erase ∅,
      |G v - (-1 : ℝ) ^ v.card * ∑ w ∈ (u \ v).powerset, (-1 : ℝ) ^ w.card * J v w| ≤
        ∑ w ∈ (u \ v).powerset, η := by
    intro v hv_er
    have hvu : v ⊆ u := Finset.mem_powerset.mp (Finset.mem_erase.mp hv_er).2
    simp only [G, hvu, ↓reduceDIte, subRectIncrement_def, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw ↦ ?_)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hp_mem : (v, w) ∈ idxSet := Finset.mem_biUnion.mpr
      ⟨v, hv_er, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
    have hδ₀_le : δ₀ ≤ δp (v, w) := by
      have hne_idx : idxSet.Nonempty := ⟨(v, w), hp_mem⟩
      simp only [δ₀, hne_idx, ↓reduceDIte]
      exact Finset.inf'_le δp hp_mem
    have hR_mesh : (restrictSubGrid hvu (dualSubPartition P τ hτ)).mesh < δp (v, w) := by
      have h1 := mesh_restrictSubGrid_le hvu (dualSubPartition P τ hτ)
      have h2 := mesh_dualSubPartition_le P τ hτ
      linarith
    exact (hδp (v, w) hp_mem _ hR_mesh _
      (isValidProdSubTag_restrict hvu (isValidProdSubTag_dualProdTag P τ hτ))).le
  calc
    |∑ v ∈ u.powerset.erase ∅,
        (G v - (-1 : ℝ) ^ v.card * ∑ w ∈ (u \ v).powerset, (-1 : ℝ) ^ w.card * J v w)| ≤
        ∑ v ∈ u.powerset.erase ∅, ∑ w ∈ (u \ v).powerset, η :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
    _ = (idxSet.card : ℝ) * η := by
      have hcard : idxSet.card =
          ∑ v ∈ u.powerset.erase ∅, ((u \ v).powerset).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun v _ ↦ Finset.card_image_of_injective _
            fun _ _ h ↦ (Prod.mk.inj h).2
        · intro v₁ _ v₂ _ hne
          refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
          obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hp₁
          obtain ⟨w₂, _, heq⟩ := Finset.mem_image.mp hp₂
          exact hne (Prod.mk.inj heq).1.symm
      have hsum : (∑ v ∈ u.powerset.erase ∅, ∑ _w ∈ (u \ v).powerset, η) =
          (∑ v ∈ u.powerset.erase ∅, (((u \ v).powerset).card : ℝ)) * η := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
      rw [hsum, hcard, Nat.cast_sum]
    _ < M * η := mul_lt_mul_of_pos_right (lt_add_one _) hη_pos
    _ = ε := by dsimp [η]; field_simp [hM_pos.ne']

/-- Subset integration by parts for corner-anchored restricted Riemann-Stieltjes integrals. -/
theorem hasSubRestrictedRSIntegral_by_parts {u w₀ : Finset (Fin N)}
    (hw₀ : w₀ ⊆ uᶜ) {f g : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (hst : ∀ m, s m ≤ t m)
    (J : Finset (Fin N) → Finset (Fin N) → ℝ)
    (hJ : ∀ v : Finset (Fin N), v.Nonempty → ∀ w ⊆ vᶜ,
      HasSubRestrictedRSIntegral v g f s t (coordSplice w s t) (J v w)) :
    HasSubRestrictedRSIntegral u f g s t (coordSplice w₀ s t)
      (subRectIncrement u (fun r ↦ f r * g r) s t (coordSplice w₀ s t) +
        ∑ v ∈ u.powerset.erase ∅, (-1 : ℝ) ^ v.card *
          ∑ w ∈ (u \ v).powerset, (-1 : ℝ) ^ w.card * J v (w ∪ w₀)) := by
  refine hasSubRestrictedRSIntegral_by_parts_anchor (fun m _ ↦ hst m)
    (fun v w ↦ J v (w ∪ w₀)) fun v hv_er w hw ↦ ?_
  have hv_ne : v.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv_er).1
  have hvu : v ⊆ u := Finset.mem_powerset.mp (Finset.mem_erase.mp hv_er).2
  have hw_uv : w ⊆ u \ v := Finset.mem_powerset.mp hw
  have hsub_compl : w ∪ w₀ ⊆ vᶜ := Finset.union_subset
    (fun i hi ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hw_uv hi)).2)
    (hw₀.trans (Finset.compl_subset_compl.mpr hvu))
  refine (hJ v hv_ne (w ∪ w₀) hsub_compl).congr_box hv_ne (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  intro i hiv
  by_cases hiu : i ∈ u
  · have hi_uv : i ∈ u \ v := Finset.mem_sdiff.mpr ⟨hiu, hiv⟩
    have hi_not_w0 : i ∉ w₀ := fun h ↦ (Finset.mem_compl.mp (hw₀ h)) hiu
    by_cases hiw : i ∈ w <;> simp [hi_uv, hiw, hi_not_w0]
  · have hi_not_uv : i ∉ u \ v := fun h ↦ hiu (Finset.mem_sdiff.mp h).1
    have hi_not_w : i ∉ w := fun h ↦ hi_not_uv (hw_uv h)
    by_cases hiw0 : i ∈ w₀ <;> simp [hi_not_uv, hi_not_w, hiw0]

/-- Young's multivariate integration by parts for restricted Riemann-Stieltjes integrals: if all
corner-anchored lower-dimensional restricted integrals `J v w` of `g` with respect to `f` exist on
`[s, t]` (`s ≤ t`), then every corner-anchored lower-dimensional restricted integral of `f` with
respect to `g` also exists, and the full integral on `[s, t]` satisfies the integration by parts
identity. -/
theorem hasRestrictedRSIntegral_by_parts {f g : (Fin N → ℝ) → ℝ}
    {s t : Fin N → ℝ} (hst : ∀ m, s m ≤ t m)
    (J : Finset (Fin N) → Finset (Fin N) → ℝ)
    (hJ : ∀ v : Finset (Fin N), v.Nonempty → ∀ w ⊆ vᶜ,
      HasSubRestrictedRSIntegral v g f s t (coordSplice w s t) (J v w)) :
    (∀ v : Finset (Fin N), v.Nonempty → ∀ w₀ ⊆ vᶜ,
      ∃ I, HasSubRestrictedRSIntegral v f g s t (coordSplice w₀ s t) I) ∧
    HasRestrictedRSIntegral f g s t
      (rectIncrement (fun r ↦ f r * g r) s t +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          (-1 : ℝ) ^ v.card * ∑ w ∈ vᶜ.powerset, (-1 : ℝ) ^ w.card * J v w) := by
  refine ⟨fun v _ w₀ hw₀ ↦ ⟨_, hasSubRestrictedRSIntegral_by_parts hw₀ hst J hJ⟩, ?_⟩
  have hmain := hasSubRestrictedRSIntegral_by_parts (u := Finset.univ) (Finset.empty_subset _)
    hst J hJ
  rw [hasRestrictedRSIntegral_def]
  have hsdiff : ∀ x : Finset (Fin N), Finset.univ \ x = xᶜ := fun x ↦ rfl
  have hun : ∀ w : Finset (Fin N), w ∪ ∅ = w := fun w ↦ Finset.union_empty w
  have hcw : coordSplice (∅ : Finset (Fin N)) s t = t := by
    ext i; simp
  simpa only [hsdiff, hun, hcw, subRectIncrement_univ] using hmain

/-- Unrestricted integration by parts corollary when `f` is continuous and in `BVHK[s, t]`, while
`g` is continuous and in `BV[s, t]`. -/
theorem hasUnrestrictedRSIntegral_by_parts_of_memBVHK_of_memBV
    {f g : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (hst : ∀ m, s m ≤ t m)
    (hf_cont : ContinuousOn f (hyperrect s t)) (hf_bvhk : MemBVHK f s t)
    (hg_cont : ContinuousOn g (hyperrect s t)) (hg_bv : MemBV g s t) :
    HasUnrestrictedRSIntegral f g s t
      (rectIncrement (fun r ↦ f r * g r) s t +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          (-1 : ℝ) ^ v.card * ∑ w ∈ vᶜ.powerset,
            (-1 : ℝ) ^ w.card * subUnrestrictedRSIntegral v g f s t (coordSplice w s t)) := by
  obtain ⟨I, hI_unr⟩ := exists_hasUnrestrictedRSIntegral_of_continuousOn_of_memBV hst hf_cont hg_bv
  have hI_res : HasRestrictedRSIntegral f g s t I := hI_unr.to_restricted
  have hJ : ∀ v : Finset (Fin N), v.Nonempty → ∀ w ⊆ vᶜ,
      HasSubRestrictedRSIntegral v g f s t (coordSplice w s t)
        (subUnrestrictedRSIntegral v g f s t (coordSplice w s t)) := fun v hv w _ ↦
    (hasSubUnrestrictedRSIntegral_subUnrestrictedRSIntegral
      (exists_corner_hasSubUnrestrictedRSIntegral_of_memBVHK hv w hst hg_cont
        hf_bvhk)).to_restricted
  have hIBP := (hasRestrictedRSIntegral_by_parts hst
    (fun v w ↦ subUnrestrictedRSIntegral v g f s t (coordSplice w s t)) hJ).2
  rwa [hI_res.unique hIBP] at hI_unr

private noncomputable def unitUniform1D {K : ℕ} (hK : 0 < K) : Partition1D 0 1 where
  n := K
  pts i := (i.1 : ℝ) / (K : ℝ)
  first_eq := by simp
  last_eq := by
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    simp [Fin.last, div_self hK_ne]
  mono i j hij := div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg K)

private theorem isStrict_unitUniform1D {K : ℕ} (hK : 0 < K) :
    IsStrictPartition1D (unitUniform1D hK) := by
  rw [isStrictPartition1D_iff]
  intro i j hij
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hK)

private theorem upper_sub_lower_unitUniform1D {K : ℕ} (hK : 0 < K)
    (c₀ : Fin (unitUniform1D hK).n) :
    (unitUniform1D hK).upper c₀ - (unitUniform1D hK).lower c₀ = 1 / (K : ℝ) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [Partition1D.upper_apply, Partition1D.lower_apply]
  rcases c₀ with ⟨iv, _⟩
  change (((iv + 1 : ℕ) : ℝ) / (K : ℝ)) - ((iv : ℝ) / (K : ℝ)) = 1 / (K : ℝ)
  push_cast; field_simp; ring

private theorem mesh_unitUniform1D_le {K : ℕ} (hK : 0 < K) :
    (unitUniform1D hK).mesh ≤ 1 / (K : ℝ) := by
  have hpos : 0 ≤ 1 / (K : ℝ) := by positivity
  rw [(unitUniform1D hK).mesh_le_iff hpos]
  intro c₀
  rw [upper_sub_lower_unitUniform1D hK c₀, abs_of_nonneg hpos]

private theorem exists_strictPartition1D_oscillatoryPrimitive_gt (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P₁ : Partition1D 0 1, IsStrictPartition1D P₁ ∧ P₁.mesh < δ ∧
      M < ∑ k : Fin P₁.n,
        |TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (P₁.upper k) -
          TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (P₁.lower k)| := by
  let φ : (Fin 1 → ℝ) → ℝ := fun x ↦ TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (x 0)
  have htop : eVitaliVariation φ 0 1 = ⊤ := by
    rw [eVitaliVariation_one_eq_eVariationOn φ (zero_le_one : (0 : ℝ) ≤ 1)]
    by_contra hne
    exact TauCeti.BoxIntegral.Examples.not_boundedVariationOn_oscillatoryPrimitive hne
  rw [eVitaliVariation_eq_iSup_strict Nat.one_pos φ 0 1] at htop
  have hgt_top : ENNReal.ofReal (max M 0) < ⊤ := ENNReal.ofReal_lt_top
  rw [← htop, lt_iSup_iff] at hgt_top
  obtain ⟨Q, hQ⟩ := hgt_top
  rw [lt_iSup_iff] at hQ
  obtain ⟨_, hQ_gt⟩ := hQ
  have hM_lt_Q : M < partitionVariation Q φ :=
    (le_max_left M 0).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_of_le_right le_rfl)).mp hQ_gt)
  obtain ⟨R₀, _, hR₀_mesh⟩ := GridPartition.exists_strict_mesh_lt
    (s := (0 : Fin 1 → ℝ)) (t := (1 : Fin 1 → ℝ)) (fun _ ↦ zero_le_one) hδ
  let R := Q.refine R₀
  have hR_strict : IsStrictGridPartition R := Q.isStrictGridPartition_refine R₀
  have hR_mesh : (R 0).mesh < δ :=
    ((R.coord_mesh_le 0).trans (Q.mesh_refine_le_right R₀)).trans_lt hR₀_mesh
  have hvar_R : M < partitionVariation R φ :=
    hM_lt_Q.trans_le (partitionVariation_le_refine_left Q R₀ φ)
  refine ⟨R 0, (isStrictGridPartition_iff.mp hR_strict) 0, hR_mesh, ?_⟩
  have heq : partitionVariation R φ =
      ∑ k : Fin (R 0).n,
        |TauCeti.BoxIntegral.Examples.oscillatoryPrimitive ((R 0).upper k) -
          TauCeti.BoxIntegral.Examples.oscillatoryPrimitive ((R 0).lower k)| := by
    rw [partitionVariation_def]
    let e1 : Fin (R 0).n ≃ R.Idx :=
      { toFun := fun k m ↦ Fin.cast (by fin_cases m; rfl) k
        invFun := fun c ↦ c 0
        left_inv := fun _ ↦ rfl
        right_inv := fun c ↦ funext fun m ↦ by fin_cases m; rfl }
    rw [← Equiv.sum_comp e1]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg abs ?_
    have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    rw [← subRectIncrement_univ _ _ _ 0, huniv1, subRectIncrement_singleton, coordDiff_apply]
    have hu : Function.update (0 : Fin 1 → ℝ) 0 (R.cellUpper (e1 k) 0) 0 = (R 0).upper k := by
      simp [e1]
    have hl : Function.update (0 : Fin 1 → ℝ) 0 (R.cellLower (e1 k) 0) 0 = (R 0).lower k := by
      simp [e1]
    dsimp only [φ]
    rw [hu, hl]
  rwa [← heq]

/-- Bivariate sharpness witness on `[0, 1]^2` with `Θ = (1, 1)`,
`f(u) = exp(∑ i, Θ i * u i)`, and `g(u) = u_0 * oscillatoryPrimitive(u_1)`:
`Θ` is strictly positive, `f` is smooth (`HasContMixedPartialsOn` and `MemBVHK`), `g` is
continuous, all lower-dimensional unrestricted corner integrals of `g` with respect to `f` exist,
and the restricted integral of `f` with respect to `g` exists, yet the unrestricted
Riemann-Stieltjes integral of `f` with respect to `g` does not exist. -/
theorem not_exists_hasUnrestrictedRSIntegral_exp_oscillatory :
    let Θ : Fin 2 → ℝ := fun _ ↦ 1
    let f : (Fin 2 → ℝ) → ℝ := fun u ↦ Real.exp (∑ i, Θ i * u i)
    let g : (Fin 2 → ℝ) → ℝ := fun u ↦
      u 0 * TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (u 1)
    IsPosParam Θ ∧
      HasContMixedPartialsOn Finset.univ f (hyperrect 0 1) ∧
      MemBVHK f 0 1 ∧
      Continuous g ∧
      (∀ v : Finset (Fin 2), v.Nonempty → ∀ w ⊆ vᶜ,
        ∃ J, HasSubUnrestrictedRSIntegral v g f 0 1 (coordSplice w 0 1) J) ∧
      (∃ I, HasRestrictedRSIntegral f g 0 1 I) ∧
      ¬ ∃ I, HasUnrestrictedRSIntegral f g 0 1 I := by
  intro Θ f g
  have hst : ∀ m : Fin 2, (0 : Fin 2 → ℝ) m ≤ (1 : Fin 2 → ℝ) m := fun _ ↦ zero_le_one
  have hΘ : IsPosParam Θ := isPosParam_iff.mpr fun _ ↦ zero_lt_one
  have hf_smooth : HasContMixedPartialsOn Finset.univ f (hyperrect 0 1) :=
    hasContMixedPartialsOn_exp_linear Finset.univ Θ (hyperrect 0 1)
  have hf_bvhk : MemBVHK f 0 1 := memBVHK_exp_linear Θ hst
  have hg_cont : Continuous g := by
    have hosc_cont : Continuous TauCeti.BoxIntegral.Examples.oscillatoryPrimitive :=
      continuous_iff_continuousAt.mpr fun r ↦
        (TauCeti.BoxIntegral.Examples.hasDerivAt_oscillatoryPrimitive r).continuousAt
    exact (continuous_apply 0).mul (hosc_cont.comp (continuous_apply 1))
  have hsub : ∀ v : Finset (Fin 2), v.Nonempty → ∀ w ⊆ vᶜ,
      ∃ J, HasSubUnrestrictedRSIntegral v g f 0 1 (coordSplice w 0 1) J :=
    fun v hv w _ ↦ exists_corner_hasSubUnrestrictedRSIntegral_of_memBVHK hv w hst
      hg_cont.continuousOn hf_bvhk
  have hres : ∃ I, HasRestrictedRSIntegral f g 0 1 I := by
    have hex : ∀ (v : Finset (Fin 2)) (w : Finset (Fin 2)),
        ∃ J : ℝ, v.Nonempty →
          HasSubUnrestrictedRSIntegral v g f 0 1 (coordSplice w 0 1) J := fun v w ↦ by
      by_cases hv : v.Nonempty
      · obtain ⟨J, hJ⟩ := exists_corner_hasSubUnrestrictedRSIntegral_of_memBVHK hv w hst
          hg_cont.continuousOn hf_bvhk
        exact ⟨J, fun _ ↦ hJ⟩
      · exact ⟨0, fun h ↦ (hv h).elim⟩
    choose J hJ using hex
    exact ⟨_, (hasRestrictedRSIntegral_by_parts hst J fun v hv w _ ↦ (hJ v w hv).to_restricted).2⟩
  refine ⟨hΘ, hf_smooth, hf_bvhk, hg_cont, hsub, hres, ?_⟩
  rintro ⟨I, hI⟩
  have huniv : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  rw [hasUnrestrictedRSIntegral_def] at hI
  obtain ⟨_, hlim⟩ := (hasSubUnrestrictedRSIntegral_of_nonempty_iff huniv).mp hI
  obtain ⟨δ, hδ_pos, hP_lim⟩ := hlim (1 / 2) (by norm_num)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / δ)
  let K : ℕ := K₀ + 1
  have hK_pos : 0 < K := Nat.succ_pos K₀
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  have h1K_lt : 1 / (K : ℝ) < δ := by
    have hgt : 1 / δ < (K : ℝ) :=
      hK₀.trans_le (Nat.cast_le.mpr (Nat.le_succ K₀))
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hK_pos)).mpr
      ((div_lt_iff₀ hδ_pos).mp hgt |> fun h ↦ by linarith)
  let P₀ : Partition1D 0 1 := unitUniform1D hK_pos
  obtain ⟨P₁, hP₁_strict, hP₁_mesh, hP₁_var⟩ :=
    exists_strictPartition1D_oscillatoryPrimitive_gt ((K : ℝ) + 1) hδ_pos
  let P : SubGridPartition (Finset.univ : Finset (Fin 2)) 0 1 :=
    fun m ↦ if m.1 = 0 then P₀ else P₁
  have hP_strict : IsStrictSubGridPartition P := by
    rw [isStrictSubGridPartition_iff]
    intro m
    fin_cases m
    · exact isStrict_unitUniform1D hK_pos
    · exact hP₁_strict
  have hP_mesh : P.mesh < δ := by
    have hle : P.mesh ≤ max (1 / (K : ℝ)) P₁.mesh := by
      rw [P.mesh_le_iff (le_max_of_le_right P₁.mesh_nonneg)]
      intro m; fin_cases m
      · exact (mesh_unitUniform1D_le hK_pos).trans (le_max_left _ _)
      · exact le_max_right _ _
    exact hle.trans_lt (max_lt h1K_lt hP₁_mesh)
  let m0 : ↥(Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ 0⟩
  let m1 : ↥(Finset.univ : Finset (Fin 2)) := ⟨1, Finset.mem_univ 1⟩
  let Δ₁ : Fin (P m1).n → ℝ := fun c1 ↦
    TauCeti.BoxIntegral.Examples.oscillatoryPrimitive ((P m1).upper c1) -
      TauCeti.BoxIntegral.Examples.oscillatoryPrimitive ((P m1).lower c1)
  let ξ_plus : P.Idx → Fin 2 → ℝ := fun c i ↦
    if i = 0 then
      if 0 ≤ Δ₁ (c m1) then (P m0).upper (c m0) else (P m0).lower (c m0)
    else (P m1).lower (c m1)
  let ξ_minus : P.Idx → Fin 2 → ℝ := fun c i ↦
    if i = 0 then
      if 0 ≤ Δ₁ (c m1) then (P m0).lower (c m0) else (P m0).upper (c m0)
    else (P m1).lower (c m1)
  have hvalid_plus : IsValidSubTag P 1 ξ_plus := isValidSubTag_iff.mpr fun c ↦ by
    rw [mem_hyperrect_iff]; intro i; fin_cases i
    · change P.cellLower c 1 0 ≤ ξ_plus c 0 ∧ ξ_plus c 0 ≤ P.cellUpper c 1 0
      rw [P.cellLower_of_mem c 1 (Finset.mem_univ 0), P.cellUpper_of_mem c 1 (Finset.mem_univ 0)]
      simp only [ξ_plus, ↓reduceIte]
      split_ifs
      · exact ⟨(P m0).lower_le_upper _, le_rfl⟩
      · exact ⟨le_rfl, (P m0).lower_le_upper _⟩
    · change P.cellLower c 1 1 ≤ ξ_plus c 1 ∧ ξ_plus c 1 ≤ P.cellUpper c 1 1
      rw [P.cellLower_of_mem c 1 (Finset.mem_univ 1), P.cellUpper_of_mem c 1 (Finset.mem_univ 1)]
      exact ⟨le_rfl, (P m1).lower_le_upper _⟩
  have hvalid_minus : IsValidSubTag P 1 ξ_minus := isValidSubTag_iff.mpr fun c ↦ by
    rw [mem_hyperrect_iff]; intro i; fin_cases i
    · change P.cellLower c 1 0 ≤ ξ_minus c 0 ∧ ξ_minus c 0 ≤ P.cellUpper c 1 0
      rw [P.cellLower_of_mem c 1 (Finset.mem_univ 0), P.cellUpper_of_mem c 1 (Finset.mem_univ 0)]
      simp only [ξ_minus, ↓reduceIte]
      split_ifs
      · exact ⟨le_rfl, (P m0).lower_le_upper _⟩
      · exact ⟨(P m0).lower_le_upper _, le_rfl⟩
    · change P.cellLower c 1 1 ≤ ξ_minus c 1 ∧ ξ_minus c 1 ≤ P.cellUpper c 1 1
      rw [P.cellLower_of_mem c 1 (Finset.mem_univ 1), P.cellUpper_of_mem c 1 (Finset.mem_univ 1)]
      exact ⟨le_rfl, (P m1).lower_le_upper _⟩
  have hb_plus := hP_lim P hP_strict hP_mesh ξ_plus hvalid_plus
  have hb_minus := hP_lim P hP_strict hP_mesh ξ_minus hvalid_minus
  have hdiff_lt : subRSSum Finset.univ f g 1 P ξ_plus -
      subRSSum Finset.univ f g 1 P ξ_minus < 1 := by
    have htri := abs_sub_le (subRSSum Finset.univ f g 1 P ξ_plus) I
      (subRSSum Finset.univ f g 1 P ξ_minus)
    have hle := le_abs_self (subRSSum Finset.univ f g 1 P ξ_plus -
      subRSSum Finset.univ f g 1 P ξ_minus)
    rw [abs_sub_comm I (subRSSum Finset.univ f g 1 P ξ_minus)] at htri
    linarith
  have hg_inc : ∀ c : P.Idx,
      subRectIncrement Finset.univ g (P.cellLower c 1) (P.cellUpper c 1) 1 =
        (1 / (K : ℝ)) * Δ₁ (c m1) := by
    intro c
    rw [subRectIncrement_univ]
    let φ : Fin 2 → ℝ → ℝ := fun i x ↦
      if i = 0 then x else TauCeti.BoxIntegral.Examples.oscillatoryPrimitive x
    have hg_prod : g = fun u : Fin 2 → ℝ ↦ ∏ i : Fin 2, φ i (u i) := by
      ext u; simp [g, φ, Fin.prod_univ_two]
    rw [hg_prod, rectIncrement_prod, Fin.prod_univ_two]
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp only [φ, ↓reduceIte, h10,
      P.cellLower_of_mem c 1 (Finset.mem_univ 0), P.cellUpper_of_mem c 1 (Finset.mem_univ 0),
      P.cellLower_of_mem c 1 (Finset.mem_univ 1), P.cellUpper_of_mem c 1 (Finset.mem_univ 1)]
    have h0 : (P m0).upper (c m0) - (P m0).lower (c m0) = 1 / (K : ℝ) :=
      upper_sub_lower_unitUniform1D hK_pos (c m0)
    exact congrArg (· * Δ₁ (c m1)) h0
  have hcell_ge : ∀ c : P.Idx,
      (1 / (K : ℝ)) ^ 2 * |Δ₁ (c m1)| ≤
        (f (ξ_plus c) - f (ξ_minus c)) *
          subRectIncrement Finset.univ g (P.cellLower c 1) (P.cellUpper c 1) 1 := by
    intro c
    rw [hg_inc c]
    let a0 := (P m0).lower (c m0)
    let b0 := (P m0).upper (c m0)
    let y1 := (P m1).lower (c m1)
    have ha0_nonneg : 0 ≤ a0 := ((P m0).lower_mem_Icc (c m0)).1
    have hy1_nonneg : 0 ≤ y1 := ((P m1).lower_mem_Icc (c m1)).1
    have hba0 : b0 - a0 = 1 / (K : ℝ) := upper_sub_lower_unitUniform1D hK_pos (c m0)
    have hexp_diff : 1 / (K : ℝ) ≤ Real.exp b0 - Real.exp a0 := by
      have heq_b : b0 = a0 + 1 / (K : ℝ) := by linarith
      rw [heq_b, Real.exp_add]
      have h1 : 1 ≤ Real.exp a0 := Real.one_le_exp ha0_nonneg
      have h2 : 1 / (K : ℝ) + 1 ≤ Real.exp (1 / (K : ℝ)) := Real.add_one_le_exp _
      nlinarith [show 0 ≤ 1 / (K : ℝ) by positivity]
    have hexp_y1 : 1 ≤ Real.exp y1 := Real.one_le_exp hy1_nonneg
    have hf_eval : ∀ x : Fin 2 → ℝ, f x = Real.exp (x 0) * Real.exp (x 1) := fun x ↦ by
      simp [f, Θ, Fin.sum_univ_two, Real.exp_add]
    rw [hf_eval, hf_eval]
    by_cases hΔ : 0 ≤ Δ₁ (c m1)
    · have hxp0 : ξ_plus c 0 = b0 := by simp [ξ_plus, hΔ, b0, m0]
      have hxm0 : ξ_minus c 0 = a0 := by simp [ξ_minus, hΔ, a0, m0]
      have hxp1 : ξ_plus c 1 = y1 := by simp [ξ_plus, y1, m1]
      have hxm1 : ξ_minus c 1 = y1 := by simp [ξ_minus, y1, m1]
      rw [hxp0, hxm0, hxp1, hxm1, abs_of_nonneg hΔ, ← sub_mul]
      have hprod_ge : 1 / (K : ℝ) ≤ (Real.exp b0 - Real.exp a0) * Real.exp y1 := by
        nlinarith [show 0 ≤ 1 / (K : ℝ) by positivity]
      have hnonneg_r : 0 ≤ (1 / (K : ℝ)) * Δ₁ (c m1) := by positivity
      calc
        (1 / (K : ℝ)) ^ 2 * Δ₁ (c m1) = (1 / (K : ℝ)) * ((1 / (K : ℝ)) * Δ₁ (c m1)) := by ring
        _ ≤ ((Real.exp b0 - Real.exp a0) * Real.exp y1) * ((1 / (K : ℝ)) * Δ₁ (c m1)) :=
          mul_le_mul_of_nonneg_right hprod_ge hnonneg_r
    · have hΔ_neg : Δ₁ (c m1) < 0 := not_le.mp hΔ
      have hxp0 : ξ_plus c 0 = a0 := by simp [ξ_plus, hΔ, a0, m0]
      have hxm0 : ξ_minus c 0 = b0 := by simp [ξ_minus, hΔ, b0, m0]
      have hxp1 : ξ_plus c 1 = y1 := by simp [ξ_plus, y1, m1]
      have hxm1 : ξ_minus c 1 = y1 := by simp [ξ_minus, y1, m1]
      rw [hxp0, hxm0, hxp1, hxm1, abs_of_neg hΔ_neg]
      have heq_neg : (Real.exp a0 * Real.exp y1 - Real.exp b0 * Real.exp y1) *
            (1 / (K : ℝ) * Δ₁ (c m1)) =
          ((Real.exp b0 - Real.exp a0) * Real.exp y1) * (1 / (K : ℝ) * (-Δ₁ (c m1))) := by ring
      rw [heq_neg]
      have hprod_ge : 1 / (K : ℝ) ≤ (Real.exp b0 - Real.exp a0) * Real.exp y1 := by
        nlinarith [show 0 ≤ 1 / (K : ℝ) by positivity]
      have hnonneg_r : 0 ≤ 1 / (K : ℝ) * (-Δ₁ (c m1)) := by
        have : 0 ≤ -Δ₁ (c m1) := by linarith
        positivity
      calc
        (1 / (K : ℝ)) ^ 2 * (-Δ₁ (c m1)) =
            (1 / (K : ℝ)) * (1 / (K : ℝ) * (-Δ₁ (c m1))) := by ring
        _ ≤ ((Real.exp b0 - Real.exp a0) * Real.exp y1) * (1 / (K : ℝ) * (-Δ₁ (c m1))) :=
          mul_le_mul_of_nonneg_right hprod_ge hnonneg_r
  let eProd : Fin K × Fin P₁.n ≃ P.Idx :=
    { toFun := fun ⟨c0, c1⟩ m ↦
        if hm : m.1 = 0 then Fin.cast (by simp [P, hm]; rfl) c0
        else Fin.cast (by
          have hm1 : m.1 = 1 := by fin_cases m <;> simp_all
          simp [P, hm1]) c1
      invFun := fun c ↦ (c m0, c m1)
      left_inv := fun ⟨c0, c1⟩ ↦ Prod.ext (by ext; simp [m0]) (by ext; simp [m1])
      right_inv := fun c ↦ funext fun m ↦ by fin_cases m <;> rfl }
  have hsum_ge : 1 < subRSSum Finset.univ f g 1 P ξ_plus -
      subRSSum Finset.univ f g 1 P ξ_minus := by
    rw [subRSSum_def, subRSSum_def, ← Finset.sum_sub_distrib]
    have h1 : (∑ c : P.Idx, (1 / (K : ℝ)) ^ 2 * |Δ₁ (c m1)|) ≤
        ∑ c : P.Idx, (f (ξ_plus c) - f (ξ_minus c)) *
          subRectIncrement Finset.univ g (P.cellLower c 1) (P.cellUpper c 1) 1 := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      simpa [sub_mul] using hcell_ge c
    have heval : ∀ (c0 : Fin K) (c1 : Fin P₁.n),
        |Δ₁ (eProd (c0, c1) m1)| =
          |TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (P₁.upper c1) -
            TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (P₁.lower c1)| :=
      fun _ _ ↦ rfl
    have h2 : (∑ c : P.Idx, (1 / (K : ℝ)) ^ 2 * |Δ₁ (c m1)|) =
        (1 / (K : ℝ)) * ∑ c1 : Fin P₁.n,
          |TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (P₁.upper c1) -
            TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (P₁.lower c1)| := by
      rw [← Equiv.sum_comp eProd, Fintype.sum_prod_type]
      simp_rw [heval, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hK_ne]
    have h3 : 1 < (1 / (K : ℝ)) * ∑ c1 : Fin P₁.n,
        |TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (P₁.upper c1) -
          TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (P₁.lower c1)| := by
      have hgt : (1 / (K : ℝ)) * ((K : ℝ) + 1) < (1 / (K : ℝ)) * ∑ c1 : Fin P₁.n,
          |TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (P₁.upper c1) -
            TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (P₁.lower c1)| :=
        mul_lt_mul_of_pos_left hP₁_var (by positivity)
      have hK1 : 1 < (1 / (K : ℝ)) * ((K : ℝ) + 1) := by
        have : (1 / (K : ℝ)) * ((K : ℝ) + 1) = 1 + 1 / (K : ℝ) := by field_simp [hK_ne]
        rw [this]
        linarith [show 0 < 1 / (K : ℝ) by positivity]
      linarith
    have hrew : (∑ c : P.Idx, (f (ξ_plus c) *
          subRectIncrement Finset.univ g (P.cellLower c 1) (P.cellUpper c 1) 1 -
        f (ξ_minus c) *
          subRectIncrement Finset.univ g (P.cellLower c 1) (P.cellUpper c 1) 1)) =
        ∑ c : P.Idx, (f (ξ_plus c) - f (ξ_minus c)) *
          subRectIncrement Finset.univ g (P.cellLower c 1) (P.cellUpper c 1) 1 :=
      Finset.sum_congr rfl fun _ _ ↦ (sub_mul _ _ _).symm
    rw [hrew]
    linarith
  linarith

end IntegrationByParts

end Papers.arxiv_2511_11110

end
